import ProvableZdr.Llama2c.Certificates.FileReader.Registered
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Instruction
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadTransport
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.FreeSymbols
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.OtherSymbols
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.Fopen
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.Fdopen
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.Fmodeflags
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.OflAdd
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.OflLock
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.OflUnlock
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.Strchr
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.Strchrnul
import ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen.FopenDecode.Strlen
import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel
import ProvableZdr.Llama2c.CallLegs.Receipts
import ProvableZdr.Llama2c.CallLegs.RowFrame
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerPublic
import ProvableZdr.Llama2c.Musl.Stdio.ReturnTimer
import ProvableZdr.Llama2c.Musl.Stdio.OpenDispatch
import ProvableZdr.Llama2c.Musl.Stdio.FdopenPublic

/-! Shell execution engine for `fopen` outside its nested `malloc(1264)` call.

    Covers all 14 shell functions (`fopen`, `__fdopen`, `__fmodeflags`,
    `__ofl_add`, `__ofl_lock`, `__ofl_unlock`, `strchr`, `__strchrnul`,
    `strlen`, `__errno_location`, `__syscall_ret`, `memset`, `__lock`,
    `__unlock`):
    - Static locality (`fopenShellLocal`), ordinary-PC exclusion (`fopenShellOrdinary`,
      giving `SiteFacts` and `¬ publicAt`), RSP liveness (`fopenShellLive`),
      file-byte preservation (`fopenShellWrites`), and decode/LOCK observation
      (`fopenShellObserved`).
    - `ShellWalk`: pure multi-step walk inside `fopenShellNames` staying at stack
      depth `≥ outer.length`, with timer-expiry commutation (`ShellWalk.expire`),
      closed-subgraph lifting (`ShellWalk.ofClosedNil`), single-block lifting
      (`ShellWalk.ofBlockStep`), stack appending (`ShellWalk.append`), and
      indexed game execution (`ShellWalk.toCut`) carrying `AllocatorInterior`,
      `NativeReplies`, `NoEntry`, `WalkReceipts.gap`, `PhysicalFacts`, and
      `KernelFacts`.
    - `inlineSyscallToCut`: inline syscall runner (`openSite` / `closeSite`)
      handling `.schedule`, `.trigger` (commuting `TimersExpired` past
      `PhaseChanged`), `.run`, and `.reply` in `2` budget steps plus live
      `armedCount`.
    - `shellReturnToCut`: final `RET` runner for `ReturnThread` in
      `fopenShellNames` handling `.schedule`, `.trigger` (via
      `CallReturn.returnedAfterExpiries`), and `.run` in `1` budget step plus
      live `armedCount`. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth.Interior Musl.Stdio Img

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

/-! ### 1. The 14-function `fopen` shell and its static certificates -/

/-- Exact 14-function shell of `fopen` outside its nested `malloc(1264)` call. -/
def fopenShellNames : List Sym := [
  "fopen",
  "__fdopen",
  "__fmodeflags",
  "__ofl_add",
  "__ofl_lock",
  "__ofl_unlock",
  "strchr",
  "__strchrnul",
  "strlen",
  "__errno_location",
  "__syscall_ret",
  "memset",
  "__lock",
  "__unlock"
]

def fopenShellCount : Sym → Nat
  | "fopen" => 19
  | "__fdopen" => 32
  | "__fmodeflags" => 10
  | "__ofl_add" => 5
  | "__ofl_lock" => 2
  | "__ofl_unlock" => 1
  | "strchr" => 2
  | "__strchrnul" => 15
  | "strlen" => 12
  | "__errno_location" => 1
  | "__syscall_ret" => 4
  | "memset" => 14
  | "__lock" => 20
  | "__unlock" => 9
  | _ => 0

theorem fopenShell_in_fileClosure {f : Sym} (hf : f ∈ fopenShellNames) :
    f ∈ Certificates.FileReader.Closure.fileClosureNames := by
  have all_ : fopenShellNames.all (fun g => Certificates.FileReader.Closure.fileClosureNames.contains g) = true := by
    decide +kernel
  have h := List.all_eq_true.mp all_ f hf
  exact List.contains_iff_mem.mp h

/-- Every block of every function in `fopenShellNames` commutes with timer expiry. -/
theorem fopenShellLocal {f : Sym} {e : Entry KernelData}
    (hf : f ∈ fopenShellNames) (found : image.entry f = some e)
    {b : Nat} {body : Body KernelData} (hb : e.func.blocks b = some body) :
    ExpiryLocal code body :=
  (Certificates.FileReader.Registered.fileRegistered_all f (fopenShell_in_fileClosure hf)).locality e found b trivial body hb

private def fopenShellOffsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 k))

private theorem fopenShellOffsetsChecked :
    entries.all (fun e => !fopenShellNames.contains e.fn.name || fopenShellOffsetsOK e) = true := by
  decide +kernel

/-- Every instruction PC of every function in `fopenShellNames` is an ordinary PC
    (disjoint from `malloc`, `calloc`, `free`, and `exit`). -/
theorem fopenShellOrdinary {f : Sym} {e : Entry KernelData}
    (hf : f ∈ fopenShellNames) (found : image.entry f = some e) (i : Nat) :
    MallocReach.ordinaryPC (e.place.pc e.fn.code i) = true := by
  obtain ⟨registered, name⟩ := Image.ofList_entry_eq_some found
  have ok := List.all_eq_true.mp fopenShellOffsetsChecked _ registered
  have contains : fopenShellNames.contains e.fn.name = true := by
    rw [name]; exact List.contains_iff_mem.mpr hf
  simp only [contains, Bool.not_true, Bool.false_or] at ok
  exact List.all_eq_true.mp ok _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))

theorem fopenShellOrdinary_of_running {l : Launch} {q : List Decision} {x : State image} {t : Thread KernelData}
    (atX : atPrefix l q = x.machine) (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (hf : t.fn ∈ fopenShellNames) : MallocReach.ordinaryPC (atPrefix l q).RIP = true := by
  obtain ⟨e, found, pc⟩ := (running_relation ag run).boundary.rip
  rw [atX, pc]
  exact fopenShellOrdinary hf found _

theorem fopenShellSites_of_running {l : Launch} {q : List Decision} {x : State image} {t : Thread KernelData}
    (atX : atPrefix l q = x.machine) (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (hf : t.fn ∈ fopenShellNames) : SiteFacts l q :=
  MallocReach.ordinarySites (fopenShellOrdinary_of_running atX ag run hf)

theorem fopenShellNotPublic_of_running {l : Launch} {q : List Decision} {x : State image} {t : Thread KernelData}
    (atX : atPrefix l q = x.machine) (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (hf : t.fn ∈ fopenShellNames) : ¬ publicAt l q :=
  MallocReach.noPublic (fopenShellOrdinary_of_running atX ag run hf)

/-- Every block of every function in `fopenShellNames` keeps RSP `(4, 4)` live at entry. -/
local macro "check_shell_live" sym:str fn:ident place:ident iseq:ident past:ident first:ident bound:num : tactic => `(tactic|
  (have known : image.entry $sym = some ⟨$fn, $place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   have checked : ∀ j : Fin $bound, decide ((4, 4) ∈ (List.getD $iseq j.val ($first $place)).map) = true := by
     decide +kernel
   intro e found b body hb
   cases Option.some.inj (known.symm.trans found)
   have hlt : b < $bound := by
     apply Nat.lt_of_not_ge
     intro hge
     have absent : (Entry.func (⟨$fn, $place⟩ : Entry KernelData)).blocks b = none := $past $place b hge
     rw [absent] at hb
     contradiction
   change (4, 4) ∈ (List.getD $iseq b ($first $place)).map
   exact of_decide_eq_true (checked ⟨b, hlt⟩)))

theorem fopenShellLive {f : Sym} (hf : f ∈ fopenShellNames) :
    ∀ e (found : image.entry f = some e) b body, e.func.blocks b = some body →
      (4, 4) ∈ ((instrs.fn f e found).instrs b).map := by
  simp only [fopenShellNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_shell_live "fopen" Fn.fopen.fn place_fopen Fn.fopen.instrs_from0 Fn.fopen.blocks_past Fn.fopen.instrs_b0 19
  · check_shell_live "__fdopen" Fn.__fdopen.fn place___fdopen Fn.__fdopen.instrs_from0 Fn.__fdopen.blocks_past Fn.__fdopen.instrs_b0 32
  · check_shell_live "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags Fn.__fmodeflags.instrs_from0 Fn.__fmodeflags.blocks_past Fn.__fmodeflags.instrs_b0 10
  · check_shell_live "__ofl_add" Fn.__ofl_add.fn place___ofl_add Fn.__ofl_add.instrs_from0 Fn.__ofl_add.blocks_past Fn.__ofl_add.instrs_b0 5
  · check_shell_live "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.instrs_from0 Fn.__ofl_lock.blocks_past Fn.__ofl_lock.instrs_b0 2
  · check_shell_live "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.instrs_from0 Fn.__ofl_unlock.blocks_past Fn.__ofl_unlock.instrs_b0 1
  · check_shell_live "strchr" Fn.strchr.fn place_strchr Fn.strchr.instrs_from0 Fn.strchr.blocks_past Fn.strchr.instrs_b0 2
  · check_shell_live "__strchrnul" Fn.__strchrnul.fn place___strchrnul Fn.__strchrnul.instrs_from0 Fn.__strchrnul.blocks_past Fn.__strchrnul.instrs_b0 15
  · check_shell_live "strlen" Fn.strlen.fn place_strlen Fn.strlen.instrs_from0 Fn.strlen.blocks_past Fn.strlen.instrs_b0 12
  · check_shell_live "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.instrs_from0 Fn.__errno_location.blocks_past Fn.__errno_location.instrs_b0 1
  · check_shell_live "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.instrs_from0 Fn.__syscall_ret.blocks_past Fn.__syscall_ret.instrs_b0 4
  · check_shell_live "memset" Fn.memset.fn place_memset Fn.memset.instrs_from0 Fn.memset.blocks_past Fn.memset.instrs_b0 14
  · check_shell_live "__lock" Fn.__lock.fn place___lock Fn.__lock.instrs_from0 Fn.__lock.blocks_past Fn.__lock.instrs_b0 20
  · check_shell_live "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.instrs_from0 Fn.__unlock.blocks_past Fn.__unlock.instrs_b0 9

/-! ### 2. Write-form preservation (`fopenShellWrites`) -/

section FopenWriteForms
open WriteForms WriteCheck

certify_file_blocks fopen 19 as wfFopen
certify_file_blocks __fdopen 32 as wfFdopen
certify_file_blocks __fmodeflags 10 as wfFmodeflags
certify_file_blocks __ofl_add 5 as wfOflAdd
certify_file_blocks __ofl_lock 2 as wfOflLock
certify_file_blocks __ofl_unlock 1 as wfOflUnlock
certify_file_blocks strchr 2 as wfStrchr
certify_file_blocks __strchrnul 15 as wfStrchrnul
certify_file_blocks strlen 12 as wfStrlen
certify_file_blocks memset 14 as wfMemset

theorem fopenShellWrites {f : Sym} (hf : f ∈ fopenShellNames) : SymbolWrites f := by
  intro e lookup
  simp only [fopenShellNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · registered_write lookup "fopen" Fn.fopen.fn place_fopen wfFopen
  · registered_write lookup "__fdopen" Fn.__fdopen.fn place___fdopen wfFdopen
  · registered_write lookup "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags wfFmodeflags
  · registered_write lookup "__ofl_add" Fn.__ofl_add.fn place___ofl_add wfOflAdd
  · registered_write lookup "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock wfOflLock
  · registered_write lookup "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock wfOflUnlock
  · registered_write lookup "strchr" Fn.strchr.fn place_strchr wfStrchr
  · registered_write lookup "__strchrnul" Fn.__strchrnul.fn place___strchrnul wfStrchrnul
  · registered_write lookup "strlen" Fn.strlen.fn place_strlen wfStrlen
  · exact sharedWrites (by decide) lookup
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "memset" Fn.memset.fn place_memset wfMemset
  · exact sharedWrites (by decide) lookup
  · exact sharedWrites (by decide) lookup

end FopenWriteForms

/-! ### 3. Instruction decode and LOCK-rule observation (`fopenShellObserved`) -/

section FopenObserve
open Observe FopenDecode

private theorem symbolFopen : Observe.Symbol "fopen" := by
  check_symbol "fopen" Fn.fopen.fn place_fopen Fn.fopen.instrs_from0 Fn.fopen.blocks_past Fn.fopen.instrs_b0
    19 decodeFopen, (quickBlocks (n := 19) (blocks := Fn.fopen.instrs_from0)
      (first := Fn.fopen.instrs_b0 place_fopen) (by decide +kernel))

private theorem symbolFdopen : Observe.Symbol "__fdopen" := by
  check_symbol "__fdopen" Fn.__fdopen.fn place___fdopen Fn.__fdopen.instrs_from0 Fn.__fdopen.blocks_past Fn.__fdopen.instrs_b0
    32 decodeFdopen, (quickBlocks (n := 32) (blocks := Fn.__fdopen.instrs_from0)
      (first := Fn.__fdopen.instrs_b0 place___fdopen) (by decide +kernel))

private theorem symbolFmodeflags : Observe.Symbol "__fmodeflags" := by
  check_symbol "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags Fn.__fmodeflags.instrs_from0 Fn.__fmodeflags.blocks_past Fn.__fmodeflags.instrs_b0
    10 decodeFmodeflags, (quickBlocks (n := 10) (blocks := Fn.__fmodeflags.instrs_from0)
      (first := Fn.__fmodeflags.instrs_b0 place___fmodeflags) (by decide +kernel))

private theorem symbolOflAdd : Observe.Symbol "__ofl_add" := by
  check_symbol "__ofl_add" Fn.__ofl_add.fn place___ofl_add Fn.__ofl_add.instrs_from0 Fn.__ofl_add.blocks_past Fn.__ofl_add.instrs_b0
    5 decodeOflAdd, (quickBlocks (n := 5) (blocks := Fn.__ofl_add.instrs_from0)
      (first := Fn.__ofl_add.instrs_b0 place___ofl_add) (by decide +kernel))

private theorem symbolOflLock : Observe.Symbol "__ofl_lock" := by
  check_symbol "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.instrs_from0 Fn.__ofl_lock.blocks_past Fn.__ofl_lock.instrs_b0
    2 decodeOflLock, (quickBlocks (n := 2) (blocks := Fn.__ofl_lock.instrs_from0)
      (first := Fn.__ofl_lock.instrs_b0 place___ofl_lock) (by decide +kernel))

private theorem symbolOflUnlock : Observe.Symbol "__ofl_unlock" := by
  check_symbol "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.instrs_from0 Fn.__ofl_unlock.blocks_past Fn.__ofl_unlock.instrs_b0
    1 decodeOflUnlock, (quickBlocks (n := 1) (blocks := Fn.__ofl_unlock.instrs_from0)
      (first := Fn.__ofl_unlock.instrs_b0 place___ofl_unlock) (by decide +kernel))

private theorem symbolStrchr : Observe.Symbol "strchr" := by
  check_symbol "strchr" Fn.strchr.fn place_strchr Fn.strchr.instrs_from0 Fn.strchr.blocks_past Fn.strchr.instrs_b0
    2 decodeStrchr, (quickBlocks (n := 2) (blocks := Fn.strchr.instrs_from0)
      (first := Fn.strchr.instrs_b0 place_strchr) (by decide +kernel))

private theorem symbolStrchrnul : Observe.Symbol "__strchrnul" := by
  check_symbol "__strchrnul" Fn.__strchrnul.fn place___strchrnul Fn.__strchrnul.instrs_from0 Fn.__strchrnul.blocks_past Fn.__strchrnul.instrs_b0
    15 decodeStrchrnul, (quickBlocks (n := 15) (blocks := Fn.__strchrnul.instrs_from0)
      (first := Fn.__strchrnul.instrs_b0 place___strchrnul) (by decide +kernel))

private theorem symbolStrlen : Observe.Symbol "strlen" := by
  check_symbol "strlen" Fn.strlen.fn place_strlen Fn.strlen.instrs_from0 Fn.strlen.blocks_past Fn.strlen.instrs_b0
    12 decodeStrlen, (quickBlocks (n := 12) (blocks := Fn.strlen.instrs_from0)
      (first := Fn.strlen.instrs_b0 place_strlen) (by decide +kernel))

theorem fopenShellSymbols {f : Sym} (hf : f ∈ fopenShellNames) : Observe.Symbol f := by
  simp only [fopenShellNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact symbolFopen
  · exact symbolFdopen
  · exact symbolFmodeflags
  · exact symbolOflAdd
  · exact symbolOflLock
  · exact symbolOflUnlock
  · exact symbolStrchr
  · exact symbolStrchrnul
  · exact symbolStrlen
  · exact Observe.symbolErrnoLocation
  · exact Observe.symbolSyscallRet
  · exact Observe.symbolMemset
  · exact Observe.symbolLock
  · exact Observe.symbolUnlock

/-- Any non-stuck user instruction inside `fopenShellNames` satisfies `Observed`.
    Covers `ShellWalk` steps (`t.step = .next u`), syscall entry steps (`t.step = .kernel ...`),
    and final `RET` steps (`ReturnThread`, where `t.index + 1 < counts.length` is false). -/
theorem fopenShellObserved {l : Launch} {x : State image} {t : Thread KernelData} {input : StepInputs}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (hf : t.fn ∈ fopenShellNames)
    (prog : ∀ F, image.func t.fn = some F → t.index + 1 < (F.counts t.label).length → t.step image ≠ .stuck) :
    Observed l x.machine (.run input) := by
  have cert := fopenShellSymbols hf
  have rel := (running_relation ag run).boundary
  obtain ⟨e, found, pc⟩ := rel.rip
  have check : checkedPC x.machine.RIP = true := pc ▸ cert.pc found _
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have bytes := fetch ag run bounds.1 bounds.2
  have valid : (requirement x.machine.RIP).holds x.machine := by
    obtain ⟨fn, label, index, ⟨v, body, k⟩, stack⟩ := t
    obtain ⟨e', found', ⟨whole, registered⟩, is, _, loc, bodyEq, counts, lock, pc', atRegs, _⟩ := rel
    dsimp only at *
    have live : (4, 4) ∈ ((instrs.fn fn e' found').instrs label).map :=
      fopenShellLive hf e' found' label _ registered
    have guards := ((cert.guards _ found' _ _ registered) live).drop index
    rw [loc] at guards
    change Guarded is at guards
    rw [pc']
    cases lock with
    | last | kernel =>
      cases guards with
      | last ordinary => simp only [InstrsOn.address, ordinary]; trivial
    | @cons _ _ map addr bytes' ops tail native _ _ =>
      have guarded : GuardedOp map addr ops := by cases guards with | cons h _ => exact h
      simp only [InstrsOn.block] at bodyEq
      subst body
      have len := congrArg List.length counts
      simp only [List.length_drop, InstrsOn.counts, List.length_cons] at len
      have positive := List.length_pos_iff.mpr tail.counts_ne_nil
      have more : index + 1 < (e'.func.counts label).length := by omega
      have count : (e'.func.counts label)[index] = ops.length := by
        have head := congrArg List.head? counts
        simp only [List.head?_drop, InstrsOn.counts, List.head?_cons] at head
        rw [List.getElem?_eq_getElem (by omega)] at head
        exact Option.some.inj head
      have func := Image.func_of_entry found'
      have advances := prog _ func more
      rw [Thread.step_inside (t := ⟨fn, label, index, ⟨v, ops.append tail.block, k⟩, stack⟩) func more] at advances
      simp only [Cursor.advance] at advances
      rw [count, Block.advance_append] at advances
      cases ran : ops.eval (dialect image.code) v k with
      | none => rw [ran] at advances; exact (advances rfl).elim
      | some pair => exact guarded x.machine atRegs ran
  refine ⟨by simp [Composition.callAt], ?_⟩
  intro q hq
  simp only [Composition.decodeAt, List.mem_singleton] at hq
  subst q
  exact decoded rfl bytes check valid

end FopenObserve

/-! ### 4. Kernel, physical, prefix, and `AllocatorRetDecision` helpers -/

theorem shellKernelBacking {l : Launch} {s z : KernelState} (old : KernelFacts l s)
    (store : z.external = { s.external with backing := z.external.backing })
    (nextPage : z.external.backing.nextPage = s.external.backing.nextPage)
    (apart : Basic.Space.FilesApart z.external) : KernelFacts l z := by
  obtain ⟨b, hb⟩ : ∃ b, z.external = { s.external with backing := b } := ⟨z.external.backing, store⟩
  have hnp : b.nextPage = s.external.backing.nextPage := by
    have : z.external.backing = b := by rw [hb]
    rwa [this] at nextPage
  have sp : Memory.space z.external = Memory.space s.external := by rw [hb]; rfl
  have ks : KernelStore z :=
    ⟨⟨by rw [hb]; exact old.noKvm.files, by rw [hb]; exact old.noKvm.vms⟩,
     fun t a h => old.noHandler t a (by
       obtain ⟨task, proc, sig, ft, fp, rest⟩ := h
       rw [hb] at ft fp; exact ⟨task, proc, sig, ft, fp, rest⟩),
     by rw [hb]; exact old.space,
     by rw [hb]; exact old.process,
     fun p hp => by rw [hb] at hp ⊢; exact hnp ▸ old.allocatedFiles p hp,
     fun a p o hl => by rw [sp] at hl; rw [hb]; exact hnp ▸ old.allocatedMappings a p o hl,
     apart⟩
  refine ⟨ks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold armedCount armedTimers; rw [hb]; exact old.armedBound
  · intro fd f st dl hd ht harmed
    apply old.timers fd f st dl _ ht harmed
    unfold LinuxUserPrelude.descriptorFile? at hd ⊢; rw [hb] at hd; exact hd
  · intro u hu; rw [hb] at hu; exact old.taskProcess u hu
  · unfold CurrentDataLimit; rw [hb]; exact old.dataLimit
  · rw [hb]; exact old.nofileLimit
  · rw [hb]; exact old.fsContext
  · rw [hb]; exact old.fileSystem
  · rw [hb]; exact old.idsMapped
  · intro id; rw [hb]; exact old.socketAbsent id
  · obtain ⟨t, p, one, g, sig⟩ := old.staged
    exact ⟨t, p, ⟨by rw [hb]; exact one.found, by rw [hb]; exact one.group,
      by rw [hb]; exact one.alone, one.robust, one.outsideInit, by rw [hb]; exact one.children,
      one.modeled, one.external, by rw [hb]; exact one.notifying,
      one.zombies.of_processes (by rw [hb])⟩, g, sig⟩
  · rw [sp]; exact old.low
  · intro t task ht; rw [hb] at ht; exact old.quiet t task ht

theorem shellKernelPhase {l : Launch} {s z : KernelState} (old : KernelFacts l s)
    (cur : s.external.current = some l.tid)
    (ph : PhaseChanged s.external z.external l.tid) : KernelFacts l z := by
  have hmem := ph.memory cur
  have sp : Memory.space z.external = Memory.space s.external := congrArg (·.getD {}) hmem.1
  have hkept := Mallocng.KernelKept.of_phase ph cur
  have hnoKvm := ph.noKvm old.noKvm
  obtain ⟨task, phase, found, _, _, hz⟩ := ph
  have hback : z.external.backing = s.external.backing := by rw [hz]; rfl
  have hfs : z.external.fileSystem = s.external.fileSystem := by rw [hz]; rfl
  have hquiet : Quiet z.external := by
    have hq := old.quiet.setTask l.tid ((old.quiet l.tid task found).withPhase phase)
    rwa [← hz] at hq
  have hnoH : ∀ t a, ¬ HandlerAt z.external t a := fun t a h => old.noHandler t a (by
    obtain ⟨t', p', sig, ft', fp', rest⟩ := h
    by_cases hteq : l.tid = t
    · subst hteq
      rw [hz, task?_setTask, ite_eq_left rfl] at ft'
      cases Option.some.inj ft'
      exact ⟨task, p', sig, found, by rw [hz] at fp'; exact fp', rest⟩
    · rw [hz, task?_setTask, ite_eq_right hteq] at ft'
      exact ⟨t', p', sig, ft', by rw [hz] at fp'; exact fp', rest⟩)
  have hsys : HeapSys z.external :=
    ⟨⟨hquiet.current, hnoKvm, hnoH⟩,
     by obtain ⟨space, hsp, hok⟩ := old.space; exact ⟨space, hmem.1.trans hsp, hok⟩,
     ⟨fun p hp => hback ▸ old.allocatedFiles p (hfs ▸ hp),
      fun a p o hl => hback ▸ old.allocatedMappings a p o (sp ▸ hl)⟩,
     by simpa only [Basic.Space.FilesApart, sp, hfs] using old.filesApart,
     by obtain ⟨proc, hpr⟩ := old.process
        exact ⟨proc, hkept.currentProcess.trans hpr⟩⟩
  exact kernelAfterKept old cur hkept hsys (sp ▸ old.low)

theorem shellPhysicalAndKernel_trigger {l : Launch} {x : State image}
    {file : OpenFileId} {opened : OpenFile} {st : Timerfd.State} {dl : Deadline} {tm : TimeState}
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (found : x.machine.external.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd st) (armed : st.timer = .armed dl) :
    Calls.AllocatorReplies.PhysicalFacts l (expiredState x file st dl tm).machine ∧
      KernelFacts l (expiredState x file st dl tm).machine := by
  let e : Expiration := ⟨file, st, dl, tm⟩
  have arm : e.armed x.machine.external := ⟨opened, found, target, armed⟩
  exact ⟨⟨e.safe phys.safe arm, pipeFrameAfterExpiry dl tm phys.pipe found target,
    ⟨phys.space.regions, phys.space.ordered,
      ⟨phys.space.allocated.files, phys.space.allocated.mapped⟩⟩, phys.apart⟩,
    e.kernel kern phys.safe arm⟩

/-- Any thread stepping via `.next u` with `outer.length ≤ u.stack.length` cannot be
    an `AllocatorRetDecision l outer`. -/
theorem notRetOfNext {l : Launch} {outer : List (Frame KernelData)} {x : State image}
    {t u : Thread KernelData} {d : Decision}
    (run : Running x l.tid t) (next : t.step image = .next u)
    (stackGe : outer.length ≤ u.stack.length) :
    ¬ AllocatorRetDecision l outer x d := by
  rintro ⟨_, t', o, rfl, run', ret⟩
  obtain rfl := run.thread_eq run'
  have hret := ret.step.symm.trans next
  cases outer with
  | nil => rw [Thread.ret_nil] at hret; cases hret
  | cons fr rest =>
    cases fr with
    | call g k gd =>
      rw [Thread.ret_call] at hret
      split at hret
      · obtain ⟨_, _, _, _, hu⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp hret)
        subst hu; simp only [List.length_cons] at stackGe; omega
      · cases hret
    | restorer =>
      rw [Thread.ret_restorer] at hret
      split at hret
      · unfold Thread.enterAt at hret
        split at hret
        · cases hret
        · obtain ⟨_, _, _, _, hu⟩ := Thread.enterFn_eq_some (Thread.Outcome.ofOption_eq_next.mp hret)
          subst hu; simp only [List.length_cons] at stackGe; omega
      · cases hret
    | signal _ => rw [Thread.ret_signal] at hret; cases hret

private theorem ofOption_ne_kernel {o : Option (Thread KernelData)} {args k r} :
    Thread.Outcome.ofOption o ≠ .kernel args k r := by
  cases o <;> simp [Thread.Outcome.ofOption]

/-- A thread entering a syscall cannot be an `AllocatorRetDecision l outer`. -/
theorem notRetOfKernel {l : Launch} {outer : List (Frame KernelData)} {x : State image}
    {t : Thread KernelData} {args k r} {d : Decision}
    (run : Running x l.tid t) (kern : t.step image = .kernel args k r) :
    ¬ AllocatorRetDecision l outer x d := by
  rintro ⟨_, t', o, rfl, run', ret⟩
  obtain rfl := run.thread_eq run'
  have hret := ret.step.symm.trans kern
  cases outer with
  | nil => rw [Thread.ret_nil] at hret; cases hret
  | cons fr rest =>
    cases fr with
    | call g k gd =>
      rw [Thread.ret_call] at hret
      split at hret
      · exact absurd hret ofOption_ne_kernel
      · cases hret
    | restorer =>
      rw [Thread.ret_restorer] at hret
      split at hret
      · exact absurd hret ofOption_ne_kernel
      · cases hret
    | signal _ => rw [Thread.ret_signal] at hret; cases hret

/-- A pending syscall cannot be an `AllocatorRetDecision l outer`. -/
theorem notRetOfPending {l : Launch} {outer : List (Frame KernelData)} {x : State image}
    {f site cont stack regs} {d : Decision}
    (pend : PendingCall x l.tid f site cont stack regs) :
    ¬ AllocatorRetDecision l outer x d := by
  rintro ⟨_, t', _, rfl, run', _⟩
  have h := pend.position.symm.trans run'.position
  cases h

theorem notRetOfNonRun {l : Launch} {outer : List (Frame KernelData)} {x : State image} {d : Decision}
    (h : ∀ i, d ≠ .run i) : ¬ AllocatorRetDecision l outer x d := by
  rintro ⟨i, _, _, rfl, _, _⟩
  exact h i rfl

theorem noEntryStep {l : Launch} {a q : List Decision} {d : Decision}
    (pref : a <+: q) (prev : OrdinaryTravel.NoEntry l a q) (notPub : ¬ publicAt l q) :
    OrdinaryTravel.NoEntry l a (q ++ [d]) := by
  intro ds lo hi lt atHeap
  simp only [List.length_append, List.length_singleton] at lt
  by_cases hlt : ds.length < q.length
  · exact prev ds lo (List.prefix_of_prefix_length_le hi (List.prefix_append q [d]) (Nat.le_of_lt hlt)) hlt atHeap
  · have hq : ds <+: q := List.prefix_of_prefix_length_le hi (List.prefix_append q [d]) (by omega)
    have eq : ds = q := hq.eq_of_length_le (by omega)
    subst eq
    exact notPub atHeap

theorem noEntryTrans {l : Launch} {a b c : List Decision}
    (_ab : a <+: b) (bc : b <+: c)
    (h1 : OrdinaryTravel.NoEntry l a b) (h2 : OrdinaryTravel.NoEntry l b c) :
    OrdinaryTravel.NoEntry l a c := by
  intro ds lo hi lt atHeap
  by_cases hlt : ds.length < b.length
  · exact h1 ds lo (List.prefix_of_prefix_length_le hi bc (Nat.le_of_lt hlt)) hlt atHeap
  · exact h2 ds (List.prefix_of_prefix_length_le bc hi (by omega)) hi lt atHeap

theorem walkReceiptsGapOfNoEntry {l : Launch} {finish a b : List Decision}
    (ab : a <+: b) (no : OrdinaryTravel.NoEntry l a b) :
    WalkReceipts l finish a b :=
  .gap ab no

theorem nativeReplies_append {l : Launch} {a b c : List Decision} {r1 r2 : List (KernelState × Decision)}
    (h1 : NativeReplies l a b r1) (h2 : NativeReplies l b c r2) :
    NativeReplies l a c (r1 ++ r2) := by
  induction h2 with
  | start => simpa using h1
  | @step ds acc prev d ih =>
    have hstep := ih.step d
    cases d <;> simpa [replyAfter, List.append_assoc] using hstep

theorem phaseChanged_expiredKernel {a b : KernelData} {tid : Tid}
    (ph : PhaseChanged a b tid) (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    PhaseChanged (expiredKernel a file st dl tm) (expiredKernel b file st dl tm) tid := by
  obtain ⟨task, phase, found, hw, hs, rfl⟩ := ph
  refine ⟨task, phase, found, hw, hs, ?_⟩
  rfl

theorem pendingRIP_of_run_call {x y : State image} {tid t args k f F site cont stack input}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (inst : t.step image = .kernel args k (.block f site cont stack))
    (siteOk : SysCall image f F site cont)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    y.machine.RIP = Machine.syscallEntry := by
  obtain ⟨task, found, user⟩ := run.user
  obtain ⟨_, eqn⟩ | ⟨_, eqn, _⟩ := Thread.step_kernel inst <;> cases eqn
  obtain ⟨body, block, calls⟩ := siteOk.block.callsSys
  have hat := (running_relation ag run).boundary
  have codeAt := hat.kernel_sys_code inst (hat.callsSys_body siteOk.func block calls)
  have store := (running_relation ag run).store
  have actual := (ag.run_syscall run.current run.position found user
    (by simpa only [Thread.withStore_eq_self store] using inst) codeAt input).1
  change VM.step image instrs.knows x (.run input) = .next y [] at go
  rw [go] at actual; cases actual
  exact (ag.machine ⟨_, _, run.position⟩).2.2.lstar

/-! ### 5. `ShellWalk`: pure steps inside `fopenShellNames` -/

/-- A pure multi-step walk inside `fopenShellNames` that never pops below `outer`. -/
inductive ShellWalk (outer : List (Frame KernelData)) : Nat → Thread KernelData → Thread KernelData → Prop where
  | zero (t : Thread KernelData) : ShellWalk outer 0 t t
  | succ {n t u v} (mem : t.fn ∈ fopenShellNames)
      (stackGe : outer.length ≤ u.stack.length)
      (body : ExpiryLocal code t.cursor.body)
      (next : t.step image = .next u)
      (rest : ShellWalk outer n u v) : ShellWalk outer (n + 1) t v

namespace ShellWalk

theorem trans {outer n m t u v} (h1 : ShellWalk outer n t u) (h2 : ShellWalk outer m u v) :
    ShellWalk outer (n + m) t v := by
  induction h1 with
  | zero => simpa using h2
  | succ mem stk body next _ ih =>
    simpa [Nat.succ_add] using ShellWalk.succ mem stk body next (ih h2)

theorem weakenStack {outer₁ outer₂ n t u} (h : ShellWalk outer₁ n t u)
    (hle : outer₂.length ≤ outer₁.length) : ShellWalk outer₂ n t u := by
  induction h with
  | zero => exact .zero _
  | succ mem stk body next _ ih => exact .succ mem (Nat.le_trans hle stk) body next ih

theorem append {outer n t u} (h : ShellWalk outer n t u) (s : List (Frame KernelData)) :
    ShellWalk (outer ++ s) n (t.withStack (t.stack ++ s)) (u.withStack (u.stack ++ s)) := by
  induction h with
  | zero => exact .zero _
  | succ mem stk body next _ ih =>
    refine .succ mem ?_ body (Thread.step_append_next next s) ih
    simp only [Thread.withStack_stack, List.length_append]
    omega

theorem toSteps {outer n t u} (h : ShellWalk outer n t u) : StepsN image n t u := by
  induction h with
  | zero => exact .zero _
  | succ _ _ _ nx _ ih => exact .succ nx ih

theorem expire {outer n t u} (h : ShellWalk outer n t u)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    ShellWalk outer n (t.withStore (expiredKernel t.cursor.store file st dl tm))
      (u.withStore (expiredKernel u.cursor.store file st dl tm)) := by
  induction h with
  | zero => exact .zero _
  | @succ _ t' u' _ mem stk body next _ ih =>
    exact .succ (u := u'.withStore (expiredKernel u'.cursor.store file st dl tm))
      mem stk body (stepExpiredOfLocal (img := image) (image_code.symm ▸ body) next file st dl tm) ih

theorem expireMany {outer n t u k} (h : ShellWalk outer n t u)
    (exp : TimersExpired t.cursor.store k) :
    ∃ k', TimersExpired u.cursor.store k' ∧ ShellWalk outer n (t.withStore k) (u.withStore k') := by
  generalize hs : t.cursor.store = m at exp
  induction exp generalizing t u with
  | refl =>
    rw [← hs, Thread.withStore_eq_self rfl]
    exact ⟨u.cursor.store, .refl _, by rw [Thread.withStore_eq_self rfl]; exact h⟩
  | @expire m0 m1 file opened st dl tm found targ armed rest ih =>
    subst hs
    have hof := congrArg KernelData.openFiles (stepsN_store h.toSteps)
    have h' := h.expire file st dl tm
    obtain ⟨k', hk', hw'⟩ := ih h' rfl
    exact ⟨k', .expire tm (hof.symm ▸ found) targ armed hk', hw'⟩

private theorem expiryLocal_advance
    {c c' : Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {k : Nat} (h : ExpiryLocal code c.body) (adv : c.advance (dialect code) k = some c') :
    ExpiryLocal code c'.body := by
  induction k generalizing c with
  | zero => cases adv; exact h
  | succ k ih =>
    rcases c with ⟨scope, body, store⟩
    cases body with
    | terminate _ =>
      simp only [Cursor.advance, Block.advance, Option.some.injEq] at adv
      subst adv; trivial
    | letOp op args next =>
      simp only [Cursor.advance, Block.advance, dialect] at adv
      cases hev : op.eval code (scope.select args) store with
      | none => simp [hev] at adv
      | some res =>
        simp only [hev] at adv
        exact ih (c := ⟨scope.push res.1, next, res.2⟩) h.2.2 adv

/-- Lift a single non-stuck `blockStep = .next u` at the start of a block in `fopenShellNames`
    to a `ShellWalk` of length `≤ max 1 (F.counts t.label).length`. -/
theorem ofBlockStep {outer t u F}
    (hF : image.func t.fn = some F) (hmem : t.fn ∈ fopenShellNames)
    (hbody : ExpiryLocal code t.cursor.body) (hstep : t.blockStep image = .next u)
    (hstk : outer.length ≤ t.stack.length) (hustk : outer.length ≤ u.stack.length) :
    ∃ n ≤ max 1 ((F.counts t.label).length - t.index), ShellWalk outer n t u := by
  generalize hm : (F.counts t.label).length - t.index = m
  induction m generalizing t with
  | zero =>
    have hlt : ¬ t.index + 1 < (F.counts t.label).length := by omega
    have hs : t.step image = .next u := by
      rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF]; exact hstep
    exact ⟨1, by omega, .succ hmem hustk hbody hs (.zero _)⟩
  | succ m ih =>
    by_cases hlt : t.index + 1 < (F.counts t.label).length
    · have hs := Thread.step_inside hF hlt
      cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
      | none =>
        rw [Thread.blockStep_of_func hF, Cursor.finish_of_advance_none hadv] at hstep
        simp [Thread.transfer] at hstep
      | some c =>
        simp only [hadv] at hs
        have hbody' : ExpiryLocal code c.body := expiryLocal_advance hbody hadv
        have hstep' : ({ t with index := t.index + 1, cursor := c } : Thread KernelData).blockStep image = .next u := by
          rw [Thread.blockStep_of_func (t := { t with index := t.index + 1, cursor := c }) hF]
          change Thread.transfer image t.fn t.label t.stack (c.finish (dialect image.code)) = .next u
          rw [Cursor.finish_of_advance hadv, ← Thread.blockStep_of_func hF]
          exact hstep
        obtain ⟨k, hkle, hw⟩ := ih (t := { t with index := t.index + 1, cursor := c })
          hF hmem hbody' hstep' hstk (by change (F.counts t.label).length - (t.index + 1) = m; omega)
        exact ⟨k + 1, by omega, .succ (u := { t with index := t.index + 1, cursor := c }) hmem hstk hbody hs hw⟩
    · have hs : t.step image = .next u := by
        rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF]; exact hstep
      exact ⟨1, by omega, .succ hmem hustk hbody hs (.zero _)⟩

/-- Execute a `ShellWalk` inside the game + site interval, delivering
    `AllocatorInterior`, `NativeReplies`, `NoEntry`, `PhysicalFacts`, `KernelFacts`,
    and the timer-shifted endpoint thread `v.withStore k` to `cont`. -/
theorem toCut {l ds x outer stop b n t v q0 y0 acc0}
    (walk : ShellWalk outer n t v)
    (inside0 : AllocatorInterior l instrs ds x outer q0 y0)
    (log0 : NativeReplies l ds q0 acc0)
    (ag0 : Agrees instrs.lifting y0)
    (run0 : Running y0 l.tid t)
    (only0 : OnlyTask y0.machine l.tid)
    (phys0 : Calls.AllocatorReplies.PhysicalFacts l y0.machine)
    (kern0 : KernelFacts l y0.machine)
    (cont : ∀ {q y k},
      TimersExpired v.cursor.store k →
      q0 <+: q →
      AllocatorInterior l instrs ds x outer q y →
      NativeReplies l ds q acc0 →
      OrdinaryTravel.NoEntry l q0 q →
      Agrees instrs.lifting y →
      Running y l.tid (v.withStore k) →
      OnlyTask y.machine l.tid →
      Calls.AllocatorReplies.PhysicalFacts l y.machine →
      KernelFacts l y.machine →
      IndexedToCut l .tokenizerBack stop q y.machine (b + armedCount y.machine.external)) :
    IndexedToCut l .tokenizerBack stop q0 y0.machine (b + (n + armedCount y0.machine.external)) := by
  have aux : ∀ (cost : Nat) {n' t' v' q y}
      (w : ShellWalk outer n' t' v')
      (hcost : cost = n' + armedCount y.machine.external)
      (hExp : TimersExpired v.cursor.store v'.cursor.store)
      (hV : v' = v.withStore v'.cursor.store)
      (hpref : q0 <+: q)
      (inside : AllocatorInterior l instrs ds x outer q y)
      (log : NativeReplies l ds q acc0)
      (noE : OrdinaryTravel.NoEntry l q0 q)
      (ag : Agrees instrs.lifting y)
      (run : Running y l.tid t')
      (only : OnlyTask y.machine l.tid)
      (phys : Calls.AllocatorReplies.PhysicalFacts l y.machine)
      (kern : KernelFacts l y.machine),
      IndexedToCut l .tokenizerBack stop q y.machine (b + cost) := by
    intro cost
    induction cost using Nat.strongRecOn with
    | ind cost ih =>
      intro n' t' v' q y w hcost hExp hV hpref inside log noE ag run only phys kern
      cases w with
      | zero _ =>
        subst hcost
        simp only [Nat.zero_add]
        rw [hV] at run
        exact cont hExp hpref inside log noE ag run only phys kern
      | @succ k t' u' v' hmem hstk hbody hnext hrest =>
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cost ≠ 0)
        have hNotRet (d : Decision) : ¬ AllocatorRetDecision l outer y d := notRetOfNext run hnext hstk
        have hZombies : NoExternalZombie y.machine.external := by
          obtain ⟨_, _, one, _, _⟩ := kern.staged; exact one.zombies
        have hObsRun (i : StepInputs) : Observed l y.machine (.run i) :=
          fopenShellObserved ag run hmem (fun _ _ _ => by rw [hnext]; simp)
        obtain ⟨_, accepted, _⟩ := instrs.run_step hnext ag run {}
        have hAdv : Advance y.machine := advanceOfProductive (step_next accepted).1 rfl
        have hStep {q'} (hpref' : q0 <+: q') (inside' : AllocatorInterior l instrs ds x outer q' y)
            (log' : NativeReplies l ds q' acc0) (noE' : OrdinaryTravel.NoEntry l q0 q') (d : Decision)
            (passive : NoOutsidePipeActions d) :
            Engine.step P y.machine d = .reject ∨
            (∃ tid, d = .schedule tid ∧ (linuxUserVM image instrs.knows).step y d = .next y []) ∨
            ∃ y' cost', (linuxUserVM image instrs.knows).step y d = .next y' [] ∧
              Observed l y.machine d ∧ cost' < cost ∧
              IndexedToCut l .tokenizerBack stop (q' ++ [d]) y'.machine (b + cost') := by
          have hNotPub' : ¬ publicAt l q' := fopenShellNotPublic_of_running inside'.physical.2 ag run hmem
          rcases ag.lone_running instrs run only hnext d with rej | ⟨rfl, sched⟩ |
            ⟨i, y', rfl, go, run', ag', only', same⟩ | ⟨file, answers, rfl, _⟩ |
            ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact .inl (step_reject.mp rej)
          · exact .inr (.inl ⟨l.tid, rfl, sched⟩)
          · have forms := BodyKeeps.cursorOfBlocks (running_relation ag run).boundary
              (fun _ found => fopenShellWrites hmem found)
            have phys' := phys.instruction forms ag run ag' run' hnext
            have storeEq := thread_step_store hnext
            have pagesEq := threadNextPage hnext
            rw [(running_relation ag run).store, (running_relation ag' run').store] at storeEq pagesEq
            have kern' := shellKernelBacking kern storeEq pagesEq phys'.apart
            have armEq : armedCount y'.machine.external = armedCount y.machine.external := by
              unfold armedCount armedTimers; rw [same.openFiles]
            have insideNext := inside'.step (hNotRet (.run i)) go
            have logNext : NativeReplies l ds (q' ++ [.run i]) acc0 := by
              simpa [replyAfter] using log'.step (.run i)
            have noENext := noEntryStep hpref' noE' hNotPub' (d := .run i)
            have rec_ := ih (k + armedCount y'.machine.external) (by omega) hrest rfl hExp hV
              (hpref'.trans (List.prefix_append _ _)) insideNext logNext noENext ag' run' only' phys' kern'
            exact .inr (.inr ⟨y', k + armedCount y'.machine.external, go, hObsRun i, by omega, rec_⟩)
          · rcases ag.trigger_every file answers with bad | ⟨opened, st, dl, tm, found, targ, armed, go, spent⟩
            · exact .inl (step_reject.mp bad)
            · have moved := (ShellWalk.succ hmem hstk hbody hnext hrest).expire file st dl tm
              have storeY : t'.cursor.store = y.machine.external := (running_relation ag run).store
              rw [storeY] at moved
              have vFiles : v'.cursor.store.openFiles = y.machine.external.openFiles := by
                have hs : StepsN image (k + 1) t' v' := by
                  clear moved
                  have toSteps : ∀ {m a b}, ShellWalk outer m a b → StepsN image m a b := by
                    intro m a b hw
                    induction hw with
                    | zero => exact .zero _
                    | succ _ _ _ nx _ ihs => exact .succ nx ihs
                  exact toSteps (.succ hmem hstk hbody hnext hrest)
                have hof := congrArg KernelData.openFiles (stepsN_store hs)
                rw [hof, storeY]
              have hExp' : TimersExpired v.cursor.store (expiredKernel v'.cursor.store file st dl tm) :=
                hExp.appendExpiry tm (vFiles ▸ found) targ armed
              have hV' : v'.withStore (expiredKernel v'.cursor.store file st dl tm) =
                  v.withStore (expiredKernel v'.cursor.store file st dl tm) := by
                let kNext := expiredKernel v'.cursor.store file st dl tm
                change v'.withStore kNext = v.withStore kNext
                rw [hV]; rfl
              obtain ⟨phys', kern'⟩ := shellPhysicalAndKernel_trigger phys kern found targ armed
              have insideNext := inside'.step (hNotRet (.trigger file answers)) go
              have logNext : NativeReplies l ds (q' ++ [.trigger file answers]) acc0 := by
                simpa [replyAfter] using log'.step (.trigger file answers)
              have noENext := noEntryStep hpref' noE' hNotPub' (d := .trigger file answers)
              have rec_ := ih (k + 1 + armedCount (expiredState y file st dl tm).machine.external)
                (by change _ < _; omega) moved rfl hExp' hV'
                (hpref'.trans (List.prefix_append _ _)) insideNext logNext noENext
                (ag.expired file st dl tm) (run.expired file st dl tm)
                (onlyTask_expiredKernel only file st dl tm) phys' kern'
              exact .inr (.inr ⟨_, _, go, ⟨by intro _ h; simp [Composition.callAt] at h, by intro _ h; simp [Composition.decodeAt] at h⟩, by change _ < _; omega, rec_⟩)
          · exact .inl (engine_reap_noExternalZombie pid hZombies)
          · exact .inl (engine_network_absent id event (kern.socketAbsent id))
          · exact passive.elim
        have hGame : ToCut l stop y.machine (b + cost) := by
          rw [show b + cost = (b + k') + 1 by omega]
          apply ToCut.turn phys.safe hAdv (facts := StateFacts.of_running ag run)
          intro d passive
          rcases hStep hpref inside log noE d passive with rej | ⟨tid, rfl, go⟩ | ⟨y', c', go, obs, lt, sub⟩
          · exact .inl (.inl rej)
          · exact .inl (.inr ⟨tid, rfl, (step_next go).1⟩)
          · exact .inr ⟨y'.machine, (step_next go).1, obs, sub.game.weaken (by omega)⟩
        have hSitesFrom : SitesFrom l .tokenizerBack q := by
          intro tail
          induction tail generalizing q hpref inside log noE with
          | nil => intro _; exact .inl (by simpa only [List.append_nil] using fopenShellSites_of_running inside.physical.2 ag run hmem)
          | cons d rest ihtail =>
            intro exhausted
            have restEx : (Ladder.trace P l.initial ((q ++ [d]) ++ rest)).ending = .exhausted := by
              simpa only [List.append_assoc, List.singleton_append] using exhausted
            have hNotPub' : ¬ publicAt l q := fopenShellNotPublic_of_running inside.physical.2 ag run hmem
            have hCovered : SiteFacts l ((q ++ [d]) ++ rest) ∨ ∃ front more, rest = front ++ more ∧
                SiteBoundary l .tokenizerBack ((q ++ [d]) ++ front) := by
              rcases hStep hpref inside log noE d (passive_of_exhausted P l.initial _ exhausted d (by simp)) with rej | ⟨tid, rfl, go⟩ | ⟨y', c', go, _, _, sub⟩
              · obtain ⟨_, _, acc_, _⟩ := prefixSuccessor exhausted
                rw [inside.physical.2, rej] at acc_; cases acc_
              · have inside' := inside.step (hNotRet (.schedule tid)) go
                have log' : NativeReplies l ds (q ++ [.schedule tid]) acc0 := by
                  simpa [replyAfter] using log.step (.schedule tid)
                have noE' := noEntryStep hpref noE hNotPub' (d := .schedule tid)
                exact ihtail (hpref.trans (List.prefix_append _ _)) inside' log' noE' restEx
              · exact sub.sites rest restEx
            rcases hCovered with facts | ⟨front, more, rfl, bnd⟩
            · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
            · exact .inr ⟨d :: front, more, rfl, by simpa only [List.append_assoc, List.singleton_append] using bnd⟩
        exact ⟨hGame, hSitesFrom⟩
  exact aux (n + armedCount y0.machine.external) walk rfl (.refl _)
    (Thread.withStore_eq_self rfl).symm (List.prefix_refl q0) inside0 log0
    (fun _ lo _ lt => by have := lo.length_le; omega) ag0 run0 only0 phys0 kern0

end ShellWalk

/-! ### 6. Closed block-level subgraphs of `fopenShellNames` -/

def blockJump (P : Sym → Nat → Bool) (f : Sym) : Target → Bool
  | .local b => P f b
  | .fn g => P g 0
  | _ => false

def blockCallEdge (P : Sym → Nat → Bool) (f : Sym) (t k : Target) : Bool :=
  match t with
  | .sys | .trap => true
  | _ => blockJump P f t && blockJump P f k

def blockTargets (P : Sym → Nat → Bool) (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => blockTargets P f next
  | _, .terminate (.br e) => blockJump P f e.target
  | _, .terminate (.condBr _ l r) => blockJump P f l.target && blockJump P f r.target
  | _, .terminate (.switchBr _ es) => es.all fun e => blockJump P f e.2.target
  | _, .terminate (.switchCall _ es k) => es.all fun e => blockCallEdge P f e.2.target k.target
  | _, .terminate (.call e k) => blockCallEdge P f e.target k.target
  | _, .terminate (.ret _ _) => true

private theorem blockTargets_advance {P f}
    {c c' : Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {k : Nat} (h : blockTargets P f c.body = true)
    (adv : c.advance (dialect code) k = some c') : blockTargets P f c'.body = true := by
  induction k generalizing c with
  | zero => cases adv; exact h
  | succ k ih =>
    rcases c with ⟨scope, body, store⟩
    cases body with
    | terminate _ =>
      simp only [Cursor.advance, Block.advance, Option.some.injEq] at adv
      subst adv; exact h
    | letOp op args next =>
      simp only [Cursor.advance, Block.advance, dialect] at adv
      cases hev : op.eval code (scope.select args) store with
      | none => simp [hev] at adv
      | some res =>
        simp only [hev] at adv
        exact ih (c := ⟨scope.push res.1, next, res.2⟩) h adv

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} {l : List (α × β)}
    (h : List.lookup k l = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      cases Option.some.inj h
      cases beq_iff_eq.mp heq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem blockTargets_eval {P f n} {body : Body KernelData n} {scope : Values Value n} {store : KernelData}
    (h : blockTargets P f body = true) :
    match body.eval (dialect code) scope store with
    | .jump loc => blockJump P f loc.label = true
    | .call loc cont => blockCallEdge P f loc.label cont.target = true
    | .returned _ => True
    | .stuck => True := by
  induction body generalizing store with
  | letOp op args next ih =>
    simp only [Block.eval, dialect]
    cases op.eval code (scope.select args) store with
    | none => trivial
    | some res => exact ih h
  | terminate term =>
    cases term with
    | br e => exact h
    | condBr c l r =>
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      simp only [Block.eval, Terminator.eval]
      cases hc : (dialect (σ := KernelData) code).truth scope[c]
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hr
      · simp only [↓reduceIte]; exact hl
    | switchBr c es =>
      simp only [Block.eval, Terminator.eval]
      cases hf : List.lookup ((dialect (σ := KernelData) code).key scope[c]) es with
      | none => trivial
      | some edge => exact List.all_eq_true.mp h _ (mem_of_lookup_eq_some hf)
    | switchCall c es k =>
      simp only [Block.eval, Terminator.eval]
      cases hf : List.lookup ((dialect (σ := KernelData) code).key scope[c]) es with
      | none => trivial
      | some edge => exact List.all_eq_true.mp h _ (mem_of_lookup_eq_some hf)
    | call e k => exact h
    | ret _ _ => trivial

/-- A decidable block-level subgraph `(f, b)` inside `fopenShellNames` that is
    closed under all jumps, calls, and call continuations. -/
structure ClosedSubgraph (P : Sym → Nat → Bool) : Prop where
  inShell : ∀ f b, P f b = true → f ∈ fopenShellNames
  closed : ∀ f e, image.entry f = some e → ∀ b body, P f b = true →
    e.func.blocks b = some body → blockTargets P f body = true

private theorem entryOfFunc {f : Sym} {F : Func KernelData} (hF : image.func f = some F) :
    ∃ e, image.entry f = some e ∧ e.func = F := by
  unfold Image.func at hF
  cases he : image.entry f with
  | none => rw [he] at hF; cases hF
  | some e => rw [he] at hF; exact ⟨e, rfl, Option.some.inj hF⟩

local macro "check_entry_zero" sym:str fn:ident place:ident hF:ident : tactic => `(tactic|
  (have found : image.func $sym = some (Entry.func ⟨$fn, $place⟩) :=
     Image.ofList_func (code := code) namesNodup (e := ⟨$fn, $place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   cases Option.some.inj (found.symm.trans $hF); rfl))

private theorem entryBlockZero {g : Sym} {F : Func KernelData}
    (hg : g ∈ fopenShellNames) (hF : image.func g = some F) :
    F.entry = 0 := by
  simp only [fopenShellNames, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_entry_zero "fopen" Fn.fopen.fn place_fopen hF
  · check_entry_zero "__fdopen" Fn.__fdopen.fn place___fdopen hF
  · check_entry_zero "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags hF
  · check_entry_zero "__ofl_add" Fn.__ofl_add.fn place___ofl_add hF
  · check_entry_zero "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock hF
  · check_entry_zero "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock hF
  · check_entry_zero "strchr" Fn.strchr.fn place_strchr hF
  · check_entry_zero "__strchrnul" Fn.__strchrnul.fn place___strchrnul hF
  · check_entry_zero "strlen" Fn.strlen.fn place_strlen hF
  · check_entry_zero "__errno_location" Fn.__errno_location.fn place___errno_location hF
  · check_entry_zero "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret hF
  · check_entry_zero "memset" Fn.memset.fn place_memset hF
  · check_entry_zero "__lock" Fn.__lock.fn place___lock hF
  · check_entry_zero "__unlock" Fn.__unlock.fn place___unlock hF

/-- Any `StepsN image n t v` starting inside a `ClosedSubgraph P` with stack frames
    all inside `P` lifts directly to `ShellWalk [] n t v`. -/
theorem ShellWalk.ofClosedNil {P : Sym → Nat → Bool} (C : ClosedSubgraph P)
    {n : Nat} {t v : Thread KernelData}
    (hsteps : StepsN image n t v)
    (htP : P t.fn t.label = true)
    (htBody : blockTargets P t.fn t.cursor.body = true)
    (htLoc : ExpiryLocal code t.cursor.body)
    (hstk : ∀ fr ∈ t.stack, ∃ g k gd, fr = .call g k gd ∧ P g k = true) :
    ShellWalk [] n t v ∧ P v.fn v.label = true ∧ ExpiryLocal code v.cursor.body ∧
      (∀ fr ∈ v.stack, ∃ g k gd, fr = .call g k gd ∧ P g k = true) := by
  induction hsteps with
  | zero => exact ⟨.zero _, htP, htLoc, hstk⟩
  | @succ k t u v hstep rest ih =>
    have hmem : t.fn ∈ fopenShellNames := C.inShell t.fn t.label htP
    obtain ⟨F, hF⟩ := Thread.step_func hstep (by simp)
    have hnextInfo : P u.fn u.label = true ∧ blockTargets P u.fn u.cursor.body = true ∧
        ExpiryLocal code u.cursor.body ∧
        (∀ fr ∈ u.stack, ∃ g k gd, fr = .call g k gd ∧ P g k = true) := by
      by_cases hinside : t.index + 1 < (F.counts t.label).length
      · rw [Thread.step_inside hF hinside] at hstep
        cases hadv : t.cursor.advance (dialect image.code) (F.counts t.label)[t.index] with
        | none => rw [hadv] at hstep; cases hstep
        | some c =>
          rw [hadv] at hstep; cases hstep
          exact ⟨htP, blockTargets_advance htBody hadv,
            ShellWalk.expiryLocal_advance htLoc hadv, hstk⟩
      · rw [Thread.step_last hF hinside] at hstep
        have hev := blockTargets_eval (scope := t.cursor.scope) (store := t.cursor.store) htBody
        change Thread.transfer image t.fn t.label t.stack
            (t.cursor.body.eval (dialect image.code) t.cursor.scope t.cursor.store) = .next u at hstep
        rw [image_code] at hstep
        cases htr : t.cursor.body.eval (dialect code) t.cursor.scope t.cursor.store with
        | stuck => rw [htr] at hstep; cases hstep
        | jump loc =>
          rw [htr] at hstep hev
          rcases loc with ⟨tg, args, st⟩
          dsimp only at hev
          cases tg with
          | «local» b' =>
            dsimp only [Thread.transfer] at hstep
            dsimp only [blockJump] at hev
            obtain ⟨F', body', hF', hb', rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp hstep)
            obtain ⟨e', he', rfl⟩ := entryOfFunc hF'
            exact ⟨hev, C.closed t.fn e' he' b' body' hev hb',
              fopenShellLocal (C.inShell t.fn b' hev) he' hb', hstk⟩
          | fn g =>
            dsimp only [Thread.transfer] at hstep
            dsimp only [blockJump] at hev
            obtain ⟨F', body', hF', hb', rfl⟩ := Thread.enterFn_eq_some (Thread.Outcome.ofOption_eq_next.mp hstep)
            obtain ⟨e', he', rfl⟩ := entryOfFunc hF'
            have h0 : e'.func.entry = 0 := entryBlockZero (C.inShell g 0 hev) hF'
            rw [h0] at hb' ⊢
            exact ⟨hev, C.closed g e' he' 0 body' hev hb',
              fopenShellLocal (C.inShell g 0 hev) he' hb', hstk⟩
          | dyn | sys | trap | sigreturn =>
            simp only [blockJump] at hev
            cases hev
        | call loc cont =>
          rw [htr] at hstep hev
          rcases loc with ⟨tg, args, st⟩
          rcases cont with ⟨ktg, kept, arity, gd⟩
          dsimp only at hev
          cases tg with
          | sys | trap =>
            dsimp only [Thread.transfer] at hstep
            cases ktg <;> cases hstep
          | dyn | sigreturn =>
            simp only [blockCallEdge, blockJump, Bool.false_and] at hev
            cases hev
          | «local» b' =>
            dsimp only [Thread.transfer] at hstep
            dsimp only [blockCallEdge, blockJump] at hev
            obtain ⟨hcall, hcont⟩ := Bool.and_eq_true_iff.mp hev
            cases ktg with
            | «local» k' =>
              dsimp only [blockJump] at hcont
              have hstk' : ∀ fr ∈ Frame.call t.fn k' gd :: t.stack,
                  ∃ g k gd', fr = .call g k gd' ∧ P g k = true := by
                intro fr hfr
                rcases List.mem_cons.mp hfr with rfl | hrest
                · exact ⟨t.fn, k', gd, rfl, hcont⟩
                · exact hstk fr hrest
              obtain ⟨F', body', hF', hb', rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp hstep)
              obtain ⟨e', he', rfl⟩ := entryOfFunc hF'
              exact ⟨hcall, C.closed t.fn e' he' b' body' hcall hb',
                fopenShellLocal (C.inShell t.fn b' hcall) he' hb', hstk'⟩
            | fn _ | dyn | sys | trap | sigreturn =>
              dsimp only [Thread.transfer] at hstep
              cases hstep
          | fn g =>
            dsimp only [Thread.transfer] at hstep
            dsimp only [blockCallEdge, blockJump] at hev
            obtain ⟨hcall, hcont⟩ := Bool.and_eq_true_iff.mp hev
            cases ktg with
            | «local» k' =>
              dsimp only [blockJump] at hcont
              have hstk' : ∀ fr ∈ Frame.call t.fn k' gd :: t.stack,
                  ∃ g k gd', fr = .call g k gd' ∧ P g k = true := by
                intro fr hfr
                rcases List.mem_cons.mp hfr with rfl | hrest
                · exact ⟨t.fn, k', gd, rfl, hcont⟩
                · exact hstk fr hrest
              obtain ⟨F', body', hF', hb', rfl⟩ := Thread.enterFn_eq_some (Thread.Outcome.ofOption_eq_next.mp hstep)
              obtain ⟨e', he', rfl⟩ := entryOfFunc hF'
              have h0 : e'.func.entry = 0 := entryBlockZero (C.inShell g 0 hcall) hF'
              rw [h0] at hb' ⊢
              exact ⟨hcall, C.closed g e' he' 0 body' hcall hb',
                fopenShellLocal (C.inShell g 0 hcall) he' hb', hstk'⟩
            | fn _ | dyn | sys | trap | sigreturn =>
              dsimp only [Thread.transfer] at hstep
              cases hstep
        | returned o =>
          rw [htr] at hstep
          cases hts : t.stack with
          | nil => rw [hts, Thread.transfer_returned, Thread.ret_nil] at hstep; cases hstep
          | cons fr rest =>
            obtain ⟨g, k', gd, rfl, hgk⟩ := hstk fr (hts ▸ List.mem_cons_self ..)
            rw [hts, Thread.transfer_returned, Thread.ret_call] at hstep
            split at hstep
            · obtain ⟨F', body', hF', hb', rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp hstep)
              obtain ⟨e', he', rfl⟩ := entryOfFunc hF'
              exact ⟨hgk, C.closed g e' he' k' body' hgk hb',
                fopenShellLocal (C.inShell g k' hgk) he' hb',
                fun fr' hfr' => hstk fr' (hts ▸ List.mem_cons_of_mem _ hfr')⟩
            · cases hstep
    obtain ⟨huP, huBody, huLoc, huStk⟩ := hnextInfo
    obtain ⟨hw, hvP, hvLoc, hvStk⟩ := ih huP huBody huLoc huStk
    exact ⟨.succ hmem (Nat.zero_le _) htLoc hstep hw, hvP, hvLoc, hvStk⟩

/-- Lift `ExecWithin image bound t o` (with `t.stack = []`) inside a `ClosedSubgraph P`
    to a `ShellWalk outer n (t.withStack outer) u` ending at `ReturnThread image outer o u`. -/
theorem ShellWalk.ofExecWithinClosed {P : Sym → Nat → Bool} (C : ClosedSubgraph P)
    {bound : Nat} {t : Thread KernelData} {o : CFG.Output Value KernelData Reg.count}
    (exec : ExecWithin image bound t o) (hempty : t.stack = [])
    (htP : P t.fn t.label = true)
    (htBody : blockTargets P t.fn t.cursor.body = true)
    (htLoc : ExpiryLocal code t.cursor.body)
    (outer : List (Frame KernelData)) :
    ∃ n ≤ bound, ∃ u, ShellWalk outer n (t.withStack outer) u ∧
      ReturnThread image outer o u ∧ u.fn ∈ fopenShellNames ∧ ExpiryLocal code u.cursor.body := by
  obtain ⟨n, u0, hle, hsteps, hdone⟩ := exec
  obtain ⟨hw0, huP, huLoc, _⟩ := ShellWalk.ofClosedNil C hsteps htP htBody htLoc
    (fun _ h => by rw [hempty] at h; cases h)
  obtain ⟨F, hF⟩ := Thread.step_func hdone (by simp)
  by_cases hinside : u0.index + 1 < (F.counts u0.label).length
  · rw [Thread.step_inside hF hinside] at hdone
    split at hdone <;> cases hdone
  · rw [Thread.step_last hF hinside] at hdone
    obtain ⟨huStk, hret⟩ := Thread.transfer_eq_done hdone
    have hw := hw0.append outer
    simp only [hempty, huStk, List.nil_append] at hw
    exact ⟨n, hle, u0.withStack outer, hw, ⟨F, hF, hinside, rfl, hret⟩, C.inShell _ _ huP, huLoc⟩

/-! ### 7. The four concrete closed subgraphs of `fopenShellNames` -/

private def shellHelperNames : List Sym := [
  "__fmodeflags", "__ofl_add", "__ofl_lock", "__ofl_unlock",
  "strchr", "__strchrnul", "strlen", "__errno_location",
  "__syscall_ret", "memset", "__lock", "__unlock"
]

def shellHelpersP (f : Sym) (b : Nat) : Bool :=
  shellHelperNames.contains f && b < fopenShellCount f

def shellPreOpenP (f : Sym) (b : Nat) : Bool :=
  if f == "fopen" then ([0, 1, 2, 3, 4, 12, 13, 14, 15] : List Nat).contains b
  else shellHelpersP f b

def shellPostMallocP (f : Sym) (b : Nat) : Bool :=
  if f == "__fdopen" then 3 ≤ b && b < 32
  else shellHelpersP f b

def shellTailP (f : Sym) (b : Nat) : Bool :=
  if f == "fopen" then ([11, 12, 15, 16, 17, 18] : List Nat).contains b
  else shellHelpersP f b

private theorem checkSubgraphSym {P : Sym → Nat → Bool} {f : Sym} {e₀ : Entry KernelData} {bound : Nat}
    (known : image.entry f = some e₀)
    (past : ∀ b, bound ≤ b → e₀.func.blocks b = none)
    (checked : ∀ j : Fin bound, (!P f j.val || (e₀.func.blocks j.val).any (blockTargets P f)) = true) :
    ∀ e, image.entry f = some e → ∀ b body, P f b = true → e.func.blocks b = some body →
      blockTargets P f body = true := by
  intro e found b body hP hb
  cases Option.some.inj (known.symm.trans found)
  have hlt : b < bound := by
    apply Nat.lt_of_not_ge
    intro hge
    rw [past b hge] at hb
    contradiction
  have row := checked ⟨b, hlt⟩
  simp only [hP, Bool.not_true, Bool.false_or, hb, Option.any_some] at row
  exact row

local macro "check_subgraph_sym" P:ident sym:str fn:ident place:ident past:ident bound:num : tactic => `(tactic|
  exact checkSubgraphSym (P := $P) (bound := $bound)
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place) (by decide +kernel))

private theorem closedSubgraph_of_shell (P : Sym → Nat → Bool)
    (hIn : ∀ f b, P f b = true → f ∈ fopenShellNames)
    (hFopen : ∀ e, image.entry "fopen" = some e → ∀ b body, P "fopen" b = true → e.func.blocks b = some body → blockTargets P "fopen" body = true)
    (hFdopen : ∀ e, image.entry "__fdopen" = some e → ∀ b body, P "__fdopen" b = true → e.func.blocks b = some body → blockTargets P "__fdopen" body = true)
    (hHelpers : ∀ f, f ∈ shellHelperNames → ∀ e, image.entry f = some e → ∀ b body, P f b = true → e.func.blocks b = some body → blockTargets P f body = true) :
    ClosedSubgraph P where
  inShell := hIn
  closed f e found b body hP hb := by
    have hf := hIn f b hP
    by_cases h1 : f = "fopen"
    · subst f; exact hFopen e found b body hP hb
    by_cases h2 : f = "__fdopen"
    · subst f; exact hFdopen e found b body hP hb
    have hh : f ∈ shellHelperNames := by
      simp only [fopenShellNames, shellHelperNames, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rest
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · exact rest
    exact hHelpers f hh e found b body hP hb

private theorem helpersBlockClosed {P : Sym → Nat → Bool}
    (hAgree : ∀ g b, g ∈ shellHelperNames → P g b = shellHelpersP g b)
    (hHelp : ∀ f, f ∈ shellHelperNames → ∀ e, image.entry f = some e →
      ∀ b body, shellHelpersP f b = true → e.func.blocks b = some body →
        blockTargets shellHelpersP f body = true) :
    ∀ f, f ∈ shellHelperNames → ∀ e, image.entry f = some e →
      ∀ b body, P f b = true → e.func.blocks b = some body → blockTargets P f body = true := by
  have monoJump : ∀ f t, blockJump shellHelpersP f t = true → blockJump P f t = true := by
    intro f t ht
    cases t with
    | «local» b =>
      have hf : f ∈ shellHelperNames := by
        simp only [blockJump, shellHelpersP, Bool.and_eq_true] at ht
        exact List.contains_iff_mem.mp ht.1
      simpa [blockJump, hAgree f b hf] using ht
    | fn g =>
      have hg : g ∈ shellHelperNames := by
        simp only [blockJump, shellHelpersP, Bool.and_eq_true] at ht
        exact List.contains_iff_mem.mp ht.1
      simpa [blockJump, hAgree g 0 hg] using ht
    | _ => cases ht
  have monoCallEdge : ∀ f t k, blockCallEdge shellHelpersP f t k = true → blockCallEdge P f t k = true := by
    intro f t k ht
    cases t with
    | sys | trap => rfl
    | «local» b =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
      exact Bool.and_eq_true_iff.mpr ⟨monoJump f (.local b) h1, monoJump f k h2⟩
    | fn g =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
      exact Bool.and_eq_true_iff.mpr ⟨monoJump f (.fn g) h1, monoJump f k h2⟩
    | dyn | sigreturn =>
      simp only [blockCallEdge, blockJump, Bool.false_and] at ht; cases ht
  have monoBody : ∀ {n} (f : Sym) (body : Body KernelData n),
      blockTargets shellHelpersP f body = true → blockTargets P f body = true := by
    intro n f body
    induction body with
    | letOp _ _ next ih => exact ih
    | terminate term =>
      cases term with
      | br e => exact monoJump f e.target
      | condBr _ l r =>
        intro h; obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨monoJump f l.target hl, monoJump f r.target hr⟩
      | switchBr _ es =>
        intro h; exact List.all_eq_true.mpr (fun e he => monoJump f e.2.target (List.all_eq_true.mp h e he))
      | switchCall _ es k =>
        intro h; exact List.all_eq_true.mpr (fun e he => monoCallEdge f e.2.target k.target (List.all_eq_true.mp h e he))
      | call e k => exact monoCallEdge f e.target k.target
      | ret _ _ => intro _; rfl
  intro f hf e found b body hP hb
  rw [hAgree f b hf] at hP
  exact monoBody f body (hHelp f hf e found b body hP hb)

private theorem shellHelpers_blocks :
    ∀ f, f ∈ shellHelperNames → ∀ e, image.entry f = some e →
      ∀ b body, shellHelpersP f b = true → e.func.blocks b = some body →
        blockTargets shellHelpersP f body = true := by
  intro f hf
  simp only [shellHelperNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_subgraph_sym shellHelpersP "__fmodeflags" Fn.__fmodeflags.fn place___fmodeflags Fn.__fmodeflags.blocks_past 10
  · check_subgraph_sym shellHelpersP "__ofl_add" Fn.__ofl_add.fn place___ofl_add Fn.__ofl_add.blocks_past 5
  · check_subgraph_sym shellHelpersP "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past 2
  · check_subgraph_sym shellHelpersP "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past 1
  · check_subgraph_sym shellHelpersP "strchr" Fn.strchr.fn place_strchr Fn.strchr.blocks_past 2
  · check_subgraph_sym shellHelpersP "__strchrnul" Fn.__strchrnul.fn place___strchrnul Fn.__strchrnul.blocks_past 15
  · check_subgraph_sym shellHelpersP "strlen" Fn.strlen.fn place_strlen Fn.strlen.blocks_past 12
  · check_subgraph_sym shellHelpersP "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1
  · check_subgraph_sym shellHelpersP "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4
  · check_subgraph_sym shellHelpersP "memset" Fn.memset.fn place_memset Fn.memset.blocks_past 14
  · check_subgraph_sym shellHelpersP "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past 20
  · check_subgraph_sym shellHelpersP "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past 9

private theorem helperInShell {f : Sym} (hf : f ∈ shellHelperNames) : f ∈ fopenShellNames := by
  simp only [shellHelperNames, fopenShellNames, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
  exact .inr (.inr hf)

theorem shellHelpers_closed : ClosedSubgraph shellHelpersP :=
  closedSubgraph_of_shell shellHelpersP
    (fun f _ h => helperInShell (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1))
    (fun _ _ _ _ h _ => by simp [shellHelpersP, shellHelperNames] at h)
    (fun _ _ _ _ h _ => by simp [shellHelpersP, shellHelperNames] at h)
    shellHelpers_blocks

theorem shellPreOpen_closed : ClosedSubgraph shellPreOpenP :=
  closedSubgraph_of_shell shellPreOpenP
    (fun f _ h => by
      unfold shellPreOpenP at h
      split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]; simp [fopenShellNames]
      · exact helperInShell (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1))
    (by check_subgraph_sym shellPreOpenP "fopen" Fn.fopen.fn place_fopen Fn.fopen.blocks_past 19)
    (fun _ _ _ _ h _ => by simp [shellPreOpenP, shellHelpersP, shellHelperNames] at h)
    (helpersBlockClosed (fun g b hg => by
      unfold shellPreOpenP
      have hne : g ≠ "fopen" := by intro heq; subst heq; simp [shellHelperNames] at hg
      simp [hne]) shellHelpers_blocks)

theorem shellPostMalloc_closed : ClosedSubgraph shellPostMallocP :=
  closedSubgraph_of_shell shellPostMallocP
    (fun f _ h => by
      unfold shellPostMallocP at h
      split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]; simp [fopenShellNames]
      · exact helperInShell (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1))
    (fun _ _ _ _ h _ => by simp [shellPostMallocP, shellHelpersP, shellHelperNames] at h)
    (by check_subgraph_sym shellPostMallocP "__fdopen" Fn.__fdopen.fn place___fdopen Fn.__fdopen.blocks_past 32)
    (helpersBlockClosed (fun g b hg => by
      unfold shellPostMallocP
      have hne : g ≠ "__fdopen" := by intro heq; subst heq; simp [shellHelperNames] at hg
      simp [hne]) shellHelpers_blocks)

theorem shellTail_closed : ClosedSubgraph shellTailP :=
  closedSubgraph_of_shell shellTailP
    (fun f _ h => by
      unfold shellTailP at h
      split at h
      · rename_i heq; rw [beq_iff_eq.mp heq]; simp [fopenShellNames]
      · exact helperInShell (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1))
    (by check_subgraph_sym shellTailP "fopen" Fn.fopen.fn place_fopen Fn.fopen.blocks_past 19)
    (fun _ _ _ _ h _ => by simp [shellTailP, shellHelpersP, shellHelperNames] at h)
    (helpersBlockClosed (fun g b hg => by
      unfold shellTailP
      have hne : g ≠ "fopen" := by intro heq; subst heq; simp [shellHelperNames] at hg
      simp [hne]) shellHelpers_blocks)

/-! ### 8. Concrete `ShellWalk` builders for `fopen`'s pure legs -/

private theorem fopenEntry : image.entry "fopen" = some ⟨Fn.fopen.fn, place_fopen⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fopen.fn, place_fopen⟩)
    (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "fopen")) rfl

private theorem fdopenEntry : image.entry "__fdopen" = some ⟨Fn.__fdopen.fn, place___fdopen⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__fdopen.fn, place___fdopen⟩)
    (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "__fdopen")) rfl

private theorem syscallRetEntry : image.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩)
    (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "__syscall_ret")) rfl

private theorem strchrEntry : image.entry "strchr" = some ⟨Fn.strchr.fn, place_strchr⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.strchr.fn, place_strchr⟩)
    (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "strchr")) rfl

private theorem fopenB4ArgsId : ∀ j : Fin Reg.count, (RegMap.args (entryMap (Fn.fopen.live 4)) 55)[j] = j := by
  decide +kernel

/-- Leg 1a: `fopen` entry → `block 4` (`openSite`, ≤ 310 steps). -/
theorem shellWalk_fopenRequest {c : Call} (h : OpenEntry.Room c) (outer : List (Frame KernelData)) :
    ∃ t w v n, n ≤ 310 ∧
      Thread.enterFn image "fopen" c.args c.mem outer = some t ∧
      ShellWalk outer n t (Fopen.block 4 Fn.fopen.b4 w (OpenEntry.requestMem c) outer) ∧
      (∀ k, (Fopen.block 4 Fn.fopen.b4 w k outer).step image = .kernel v k (.block "fopen" 4 5 outer)) ∧
      OpenEntry.Request c v ∧ v[22] = c.args[22] := by
  obtain ⟨t0, w, v, ent0, ⟨n, hle, hsteps⟩, hsys, req, df⟩ := Fopen.request h []
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enterFn_eq_some ent0
  have hFopen : image.func "fopen" = some (Fn.fopen.ir place_fopen) := Fopen.lookup
  rw [hFopen] at hF; cases hF
  have h0 : (Fn.fopen.ir place_fopen).entry = 0 := rfl
  rw [h0] at hb
  have hLoc := fopenShellLocal (by decide) fopenEntry hb
  have hTgt := shellPreOpen_closed.closed "fopen" _ fopenEntry 0 body (by decide) hb
  obtain ⟨hw0, _, _, _⟩ := ShellWalk.ofClosedNil shellPreOpen_closed hsteps (show shellPreOpenP "fopen" 0 = true by decide) hTgt hLoc (fun _ h => by cases h)
  have hw := hw0.append outer
  simp only [List.nil_append] at hw
  have ent : Thread.enterFn image "fopen" c.args c.mem outer =
      some ⟨"fopen", 0, 0, ⟨c.args, body, c.mem⟩, outer⟩ := by
    rw [Thread.enterFn_stack (stack := []) outer, ent0]; rfl
  have hsysAll : ∀ k, (Fopen.block 4 Fn.fopen.b4 w k outer).step image =
      .kernel v k (.block "fopen" 4 5 outer) := by
    have same (m : KernelData) (s : List (Frame KernelData)) :
        (Fopen.block 4 Fn.fopen.b4 w m s).step image = .kernel w m (.block "fopen" 4 5 s) := by
      apply KernelStep.instruction Fopen.openSite
      rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b4_eval, Thread.transfer_call_sys]
      congr 1
      change w.select (RegMap.args (entryMap (Fn.fopen.live 4)) 55) = w
      apply Vector.ext; intro i hi
      simp only [Values.getElem_select]
      exact congrArg (fun j : Fin Reg.count => w[j]) (fopenB4ArgsId ⟨i, hi⟩)
    have hEq := (same (OpenEntry.requestMem c) []).symm.trans hsys
    cases hEq
    intro k; exact same k outer
  exact ⟨_, w, v, n, hle, ent, hw, hsysAll, req, df⟩

/-- Shared `fopen` `b5 → __syscall_ret → b6` normalization walk (≤ 17 steps). -/
theorem shellWalk_normalize {v : Regs} {m : KernelData} (h : Fopen.NormRoom v m)
    (outer : List (Frame KernelData)) :
    ∃ w k n, n ≤ 17 ∧
      ShellWalk outer n (Fopen.block 5 Fn.fopen.b5 v m outer) (Fopen.block 6 Fn.fopen.b6 w k outer) ∧
      Fopen.Normal v m w k := by
  have jump : ∃ u, (Fopen.block 5 Fn.fopen.b5 v m outer).blockStep image = .ofOption
      (Thread.enterFn image "__syscall_ret" u (Fopen.spilled v m) (.call "fopen" 6 (some ⟨64, Fopen.normPC⟩) :: outer)) ∧
      word u 7 = word v 0 ∧ word u 4 = word v 4 - 8 ∧ word u 53 = word v 53 ∧ CalleeSavedKept v u := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b5_eval]; dsimp only
    erw [ite_eq_left h.write]; exact ⟨_, rfl, rfl, rfl, rfl, CalleeSavedKept.refl _⟩
  obtain ⟨u, jump, raw, sp, fs, saved⟩ := jump
  let child : Call := ⟨u, Fopen.spilled v m⟩
  have fr := KeptBytes.store m (word v 4 - 8) Fopen.normPC
  have pc : child.ret = Fopen.normPC := by
    change memLoad (Fopen.spilled v m) (word u 4) 64 = _; rw [sp]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.write
  have pre : (Musl.syscallRetSpec image.code).pre (u, Fopen.spilled v m) u (Fopen.spilled v m) := by
    refine ⟨rfl, rfl, ?_, ?_, fun err => h.errno (raw ▸ err) u sp fs⟩
    · change Readable _ (word u 4) 8; rw [sp]; exact fr.readable h.read
    · change child.ret.toNat < _; rw [pc]; decide
  obtain ⟨t0, o, ent0, exec0, post⟩ := syscallRet_within (u, Fopen.spilled v m) u (Fopen.spilled v m) pre
  obtain ⟨ret, val, kept, err, ok⟩ := syscallRet_post child post
  have accept : Frame.accepts (some ⟨64, Fopen.normPC⟩) o.tag = true := by rw [ret.1, pc]; rfl
  have ent1 : Thread.enterFn image "__syscall_ret" u (Fopen.spilled v m)
      (.call "fopen" 6 (some ⟨64, Fopen.normPC⟩) :: outer) =
      some (t0.withStack (.call "fopen" 6 (some ⟨64, Fopen.normPC⟩) :: outer)) := by
    rw [Thread.enterFn_stack (stack := []) _, ent0]; rfl
  rw [ent1] at jump
  have hLoc5 : ExpiryLocal code (Fn.fopen.b5 place_fopen) :=
    fopenShellLocal (by decide) fopenEntry (b := 5) rfl
  obtain ⟨n1, hn1, hw1⟩ := ShellWalk.ofBlockStep (outer := outer) Fopen.lookup (show "fopen" ∈ fopenShellNames by decide) hLoc5
    jump (Nat.le_refl _) (by simp)
  obtain ⟨F0, body0, hF0, hb0, rfl⟩ := Thread.enterFn_eq_some ent0
  have hSrFunc : image.func "__syscall_ret" = some (Fn.__syscall_ret.ir place___syscall_ret) :=
    Image.func_of_entry syscallRetEntry
  rw [hSrFunc] at hF0; cases hF0
  have h0 : (Fn.__syscall_ret.ir place___syscall_ret).entry = 0 := rfl
  rw [h0] at hb0
  have hLocSr := fopenShellLocal (by decide) syscallRetEntry hb0
  have hTgtSr := shellHelpers_closed.closed "__syscall_ret" _ syscallRetEntry 0 body0 (by decide) hb0
  obtain ⟨n2, hn2, uRet, hw2, retU, uMem, uLoc⟩ :=
    ShellWalk.ofExecWithinClosed shellHelpers_closed exec0 rfl (show shellHelpersP "__syscall_ret" 0 = true by decide) hTgtSr hLocSr
      (.call "fopen" 6 (some ⟨64, Fopen.normPC⟩) :: outer)
  have hPop : uRet.step image = .next (Fopen.block 6 Fn.fopen.b6 o.values o.store outer) := by
    rw [retU.step, Thread.ret_call_of_accepts accept, Thread.enter_of_func Fopen.lookup]; rfl
  have hw : ShellWalk outer (n1 + (n2 + 1)) (Fopen.block 5 Fn.fopen.b5 v m outer)
      (Fopen.block 6 Fn.fopen.b6 o.values o.store outer) :=
    hw1.trans ((hw2.weakenStack (by simp)).trans (.succ uMem (Nat.le_refl _) uLoc hPop (.zero _)))
  have same : word o.values 4 = word v 4 := by rw [ret.2.1]; change word u 4 + 8 = _; rw [sp]; bv_omega
  have ranges : [(word v 4 - 8, 8)] ++ Musl.Stdio.errnoWrites child = Fopen.normRanges v m := by
    change _ ++ [(word u 4 - 16, 8), (word u 4 - 32, 8), (Musl.errnoSlot _ (word u 53), 4)] = _
    rw [sp, fs]; rfl
  have hlen5 : max 1 ((Fn.fopen.ir place_fopen).counts 5).length ≤ 2 := by decide +kernel
  refine ⟨o.values, o.store, n1 + (n2 + 1), by simp only [Nat.sub_zero] at hn1; dsimp only at hn2; omega, hw,
    ⟨saved.trans ret.2.2, same, ?_, ranges ▸ fr.trans kept, ?_, fun e => ok (raw ▸ e)⟩⟩
  · rw [val]; change (if Musl.ErrorResult (word u 7) then -1 else word u 7) = _; rw [raw]
  · intro e; rw [← fs, ← raw]; exact err (raw ▸ e)

private theorem shellWalk_toSteps {outer n t u} (h : ShellWalk outer n t u) : StepsN image n t u := by
  induction h with
  | zero => exact .zero _
  | succ _ _ _ nx _ ih => exact .succ nx ih

/-- Leg 1b-denied: `fopen` `b5 → b6 → b15 → b12 → ReturnThread` (≤ 30 steps). -/
theorem shellWalk_denied {c : Call} {v : Regs} {m : KernelData}
    (r : Fopen.Saved c v) (room : Fopen.NormRoom v m) (bad : Musl.ErrorResult (word v 0))
    (f : Fopen.Footer c m) (ret : c.Returnable)
    (apart : ∀ i : Fopen.Slot, i.val ≤ 4 → ∀ x ∈ Fopen.normRanges v m, Apart m (StackWords.slot c i) 8 x.1 x.2)
    (outer : List (Frame KernelData)) :
    ∃ o n u, n ≤ 30 ∧
      ShellWalk outer n (Fopen.block 5 Fn.fopen.b5 v m outer) u ∧
      ReturnThread image outer o u ∧ u.fn ∈ fopenShellNames ∧ ExpiryLocal code u.cursor.body ∧
      c.Returns o ∧ word o.values 0 = 0 ∧
      KeptBytes m o.store (Fopen.normRanges v m) ∧
      memLoad o.store (Musl.errnoSlot (Fopen.spilled v m) (word v 53)) 32 = (-(word v 0)).setWidth 32 ∧
      o.values[22].get 1 = v[22].get 1 := by
  obtain ⟨w, k, n1, hn1, hw1_0, norm⟩ := shellWalk_normalize room []
  have regs := r.kept norm.sp norm.saved
  have ax : word w 0 = -1 := norm.ax.trans (ite_eq_left bad)
  have neg : ∃ w1, (Fopen.block 6 Fn.fopen.b6 w k []).blockStep image = .next (Fopen.block 15 Fn.fopen.b15 w1 k []) ∧
      Fopen.Remain c w1 := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b6_eval]; unfold word at ax; rw [ax]
    simp only [BitVec.and_self, Refine.testFlags_SF]
    exact ⟨_, rfl, ⟨regs.sp, regs.r14, regs.r15, regs.ctrl⟩⟩
  obtain ⟨w1, jump0, reg1⟩ := neg
  have hLoc6 : ExpiryLocal code (Fn.fopen.b6 place_fopen) :=
    fopenShellLocal (by decide) fopenEntry (b := 6) rfl
  obtain ⟨n2, hn2, hw2_0⟩ := ShellWalk.ofBlockStep (outer := []) Fopen.lookup (show "fopen" ∈ fopenShellNames by decide) hLoc6
    jump0 (Nat.le_refl _) (Nat.le_refl _)
  have zero : ∃ u1, (Fopen.block 15 Fn.fopen.b15 w1 k []).blockStep image = .next (Fopen.block 12 Fn.fopen.b12 u1 k []) ∧
      Fopen.Remain c u1 ∧ word u1 2 = 0 := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b15_eval]
    exact ⟨_, rfl, ⟨reg1.sp, reg1.r14, reg1.r15, reg1.ctrl⟩, rfl⟩
  obtain ⟨u1, step15, r1, dx⟩ := zero
  obtain ⟨o, ep, abi, val, mem⟩ := Fopen.finish (f.kept norm.frame apart) ret r1
  have exec15 : ExecWithin image 9 (Fopen.block 15 Fn.fopen.b15 w1 k []) o :=
    (StepsLe.blockAt Fopen.lookup step15 (n := 2) (by decide)).exec ep
  have hLoc15 : ExpiryLocal code (Fn.fopen.b15 place_fopen) :=
    fopenShellLocal (by decide) fopenEntry (b := 15) rfl
  have hTgt15 := shellTail_closed.closed "fopen" _ fopenEntry 15 _ (by decide) rfl
  obtain ⟨n3, hn3, uRet, hw3, retU, uMem, uLoc⟩ :=
    ShellWalk.ofExecWithinClosed shellTail_closed exec15 rfl (show shellTailP "fopen" 15 = true by decide) hTgt15 hLoc15 outer
  have hlen6 : max 1 ((Fn.fopen.ir place_fopen).counts 6).length ≤ 4 := by decide +kernel
  have hw1 := hw1_0.append outer
  have hw2 := hw2_0.append outer
  simp only [List.nil_append] at hw1 hw2
  have hw := (hw1.trans hw2).trans hw3
  have execAll : ExecWithin image 30 (Fopen.block 5 Fn.fopen.b5 v m []) o := by
    have p1 : StepsLe image 17 (Fopen.block 5 Fn.fopen.b5 v m []) (Fopen.block 6 Fn.fopen.b6 w k []) :=
      ⟨n1, hn1, shellWalk_toSteps hw1_0⟩
    have p2 : StepsLe image 4 (Fopen.block 6 Fn.fopen.b6 w k []) (Fopen.block 15 Fn.fopen.b15 w1 k []) :=
      ⟨n2, by simp only [Nat.sub_zero] at hn2; omega, shellWalk_toSteps hw2_0⟩
    exact (p1.trans p2).exec exec15
  have ent5 : Thread.enter image "fopen" 5 v m [] = some (Fopen.block 5 Fn.fopen.b5 v m []) := by
    rw [Thread.enter_of_func Fopen.lookup]; rfl
  have hDF : o.values[22].get 1 = v[22].get 1 :=
    congrArg (Value.get 1) (Musl.Stdio.Direction.within (by decide) ent5 execAll)
  exact ⟨o, n1 + n2 + n3, uRet, by simp only [Nat.sub_zero] at hn2; omega,
    hw, retU, uMem, uLoc, abi, val.trans dx, mem ▸ norm.frame, mem ▸ norm.errno bad, hDF⟩

/-- Leg 1c part 1: `fopen` `b5 → b6 → b7 → b10 → __fdopen b0` (≤ 26 steps). -/
theorem shellWalk_toChild {c : Call} {token : Bool} {v : Regs} {m : KernelData}
    (r : Fopen.Saved c v) (room : Fopen.NormRoom v m) (ax : word v 0 = Fopen.fd token)
    (write : Writable code m (StackWords.slot c (6 : Fopen.Slot)) 8)
    (outer : List (Frame KernelData)) :
    ∃ inner u n, n ≤ 26 ∧
      Thread.enterFn image "__fdopen" inner.args inner.mem (Fopen.childFrame :: outer) = some u ∧
      ShellWalk outer n (Fopen.block 5 Fn.fopen.b5 v m outer) u ∧
      Fopen.Child c inner (Fopen.spilled v m) token ∧ inner.args[22] = v[22] := by
  obtain ⟨w, k, n1, hn1, hw1_0, norm⟩ := shellWalk_normalize room []
  have ok : ¬ Musl.ErrorResult (word v 0) := by rw [ax]; cases token <;> decide
  have val := norm.ax.trans (ite_eq_right (α := Ptr) ok)
  obtain rfl := norm.success ok
  have reg := r.kept norm.sp norm.saved
  have spill := KeptBytes.store m (word v 4 - 8) Fopen.normPC
  have axW : word w 0 = Fopen.fd token := val.trans ax
  have wr' : Writable code (Fopen.spilled v m) (StackWords.slot c (6 : Fopen.Slot)) 8 := spill.writable write
  have pos : ∃ w1, (Fopen.block 6 Fn.fopen.b6 w (Fopen.spilled v m) []).blockStep image =
      .next (Fopen.block 7 Fn.fopen.b7 w1 (Fopen.spilled v m) []) ∧
      Fopen.Saved c w1 ∧ word w1 5 = Fopen.fd token ∧ word w1 8 = Fopen.fd token := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b6_eval]; unfold word at axW; rw [axW]
    cases token <;> simp only [Fopen.fd, Bool.false_eq_true, ↓reduceIte, BitVec.and_self, Refine.testFlags_SF]
    all_goals exact ⟨_, rfl, ⟨⟨reg.sp, reg.r14, reg.r15, reg.ctrl⟩, reg.mode, reg.r12, reg.flags⟩, rfl, rfl⟩
  obtain ⟨w1, b67, reg1, bp1, id1⟩ := pos
  have skip : ∃ w2, (Fopen.block 7 Fn.fopen.b7 w1 (Fopen.spilled v m) []).blockStep image =
      .next (Fopen.block 10 Fn.fopen.b10 w2 (Fopen.spilled v m) []) ∧
      Fopen.Saved c w2 ∧ word w2 5 = Fopen.fd token ∧ word w2 8 = Fopen.fd token := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b7_eval]
    have flags : Value.get 64 w1[13] = 0 := reg1.flags
    rw [flags]
    exact ⟨_, rfl, ⟨⟨reg1.sp, reg1.r14, reg1.r15, reg1.ctrl⟩, reg1.mode, reg1.r12, rfl⟩, bp1, id1⟩
  obtain ⟨w2, b710, reg2, bp2, id2⟩ := skip
  have atLink : Value.get 64 w2[4] - 8 = StackWords.slot c (6 : Fopen.Slot) := by
    change word w2 4 - 8 = _; rw [reg2.sp]; unfold StackWords.slot; dsimp; bv_omega
  have jump : ∃ args, (Fopen.block 10 Fn.fopen.b10 w2 (Fopen.spilled v m) []).blockStep image =
      .ofOption (Thread.enterFn image "__fdopen" args (Fopen.childMem c (Fopen.spilled v m)) [Fopen.childFrame]) ∧
      Fopen.Child c ⟨args, Fopen.childMem c (Fopen.spilled v m)⟩ (Fopen.spilled v m) token := by
    rw [Thread.blockStep_enter Fopen.lookup, Fn.fopen.b10_eval, atLink, image_code, ite_eq_left wr']
    unfold word at id2; rw [id2]
    refine ⟨_, rfl, ⟨reg2.mode, ?_, bp2, rfl, rfl, reg2.r14, reg2.r15, reg2.ctrl⟩⟩
    cases token <;> rfl
  obtain ⟨args, b10, child⟩ := jump
  have entered : ∃ u0, Thread.enterFn image "__fdopen" args (Fopen.childMem c (Fopen.spilled v m)) [Fopen.childFrame] = some u0 := by
    change ∃ u0, Thread.enterFn image (OpenEntry.name true) _ _ _ = some u0
    rw [Thread.enterFn_of_func (OpenEntry.lookup true)]; exact ⟨_, rfl⟩
  obtain ⟨u0, ent0⟩ := entered
  rw [ent0] at b10
  obtain ⟨n2, hn2, hw2_0⟩ := ShellWalk.ofBlockStep (outer := []) Fopen.lookup (show "fopen" ∈ fopenShellNames by decide)
    (fopenShellLocal (by decide) fopenEntry (b := 6) rfl) b67 (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨n3, hn3, hw3_0⟩ := ShellWalk.ofBlockStep (outer := []) Fopen.lookup (show "fopen" ∈ fopenShellNames by decide)
    (fopenShellLocal (by decide) fopenEntry (b := 7) rfl) b710 (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨n4, hn4, hw4_0⟩ := ShellWalk.ofBlockStep (outer := []) Fopen.lookup (show "fopen" ∈ fopenShellNames by decide)
    (fopenShellLocal (by decide) fopenEntry (b := 10) rfl) b10 (Nat.le_refl _) (by simp [Thread.enterFn_stack_eq ent0])
  have hw0 := ((hw1_0.trans hw2_0).trans hw3_0).trans hw4_0
  have hlen6 : max 1 ((Fn.fopen.ir place_fopen).counts 6).length ≤ 4 := by decide +kernel
  have hlen7 : max 1 ((Fn.fopen.ir place_fopen).counts 7).length ≤ 2 := by decide +kernel
  have hlen10 : max 1 ((Fn.fopen.ir place_fopen).counts 10).length ≤ 3 := by decide +kernel
  have hDF : args[22] = v[22] := by
    have ent5 : Thread.enter image "fopen" 5 v m [] = some (Fopen.block 5 Fn.fopen.b5 v m []) := by
      rw [Thread.enter_of_func Fopen.lookup]; rfl
    have hrun := Musl.Stdio.Direction.steps ⟨_, Nat.le_refl _, shellWalk_toSteps hw0⟩
      (show Musl.Stdio.Direction.Start v[22] (Fopen.block 5 Fn.fopen.b5 v m []) from
        ⟨"fopen", 5, v, m, [], by decide, trivial, rfl, ent5⟩).running
    exact Musl.Stdio.Direction.enterFnDF ent0 hrun
  have hw := hw0.append outer
  rw [Thread.enterFn_stack_eq ent0] at hw
  simp only [List.nil_append, List.cons_append] at hw
  have ent : Thread.enterFn image "__fdopen" args (Fopen.childMem c (Fopen.spilled v m)) (Fopen.childFrame :: outer) =
      some (u0.withStack (Fopen.childFrame :: outer)) := by
    rw [Thread.enterFn_stack (stack := [Fopen.childFrame]) (Fopen.childFrame :: outer), ent0]; rfl
  exact ⟨⟨args, Fopen.childMem c (Fopen.spilled v m)⟩, u0.withStack (Fopen.childFrame :: outer), n1 + n2 + n3 + n4,
    by simp only [Nat.sub_zero] at hn2 hn3 hn4; omega, ent, hw, child, hDF⟩

/-- Leg 1c part 2: `__fdopen` b0 → `strchr` → `__fdopen` b1 → `__fdopen` b2 → `malloc` b0 (≤ 64 steps). -/
theorem shellWalk_fdopenToMalloc {c : Call} (h : OpenEntry.Entry c)
    (outer : List (Frame KernelData)) :
    ∃ t w u n, n ≤ 64 ∧
      Thread.enterFn image "__fdopen" c.args c.mem (Fopen.childFrame :: outer) = some t ∧
      Thread.enterFn image "malloc" w (OpenEntry.callMem c true) (OpenEntry.calledFrame true :: Fopen.childFrame :: outer) = some u ∧
      ShellWalk outer n t u ∧ OpenEntry.Live c true w ∧ w[22] = c.args[22] := by
  obtain ⟨v, call0, stack0, ptr0, char0, regs0⟩ := OpenEntry.push h true []
  let inner : ModeSearch.Context := ⟨⟨v, OpenEntry.linked c true⟩, OpenEntry.mode c, .validate⟩
  have sp : inner.rsp = c.rsp - 48 := stack0
  have pc : inner.ret = OpenEntry.returnPC true := by
    change memLoad (StackWords.save c (OpenEntry.spills c true) c.mem) (word v 4) 64 = _
    rw [stack0, StackWords.save_append]
    apply memLoad_memStore_kernel code _ _ (by decide) (by decide)
    exact (StackWords.save_kept c (OpenEntry.pushed c true) c.mem).writable (h.room.write 6 (by decide))
  have pre : ModeSearch.spec.pre inner v inner.mem := by
    refine ⟨⟨rfl, rfl⟩, h.ready (OpenEntry.spills c true) v .validate 6 (by decide) stack0 ptr0 char0 ?_⟩
    change inner.ret.toNat < Memory.userLimit; rw [pc]; decide
  obtain ⟨tStr0, oStr, entStr0, execStr0, postStr⟩ := ModeSearch.within inner v inner.mem pre
  obtain ⟨retStr, axStr, memStr⟩ := postStr
  have accepted : Frame.accepts (some ⟨64, OpenEntry.returnPC true⟩) oStr.tag = true := by
    rw [retStr.1, pc]; decide
  have entStr1 : Thread.enterFn image "strchr" v (OpenEntry.linked c true)
      [.call (OpenEntry.name true) 1 (some ⟨64, OpenEntry.returnPC true⟩)] =
      some (tStr0.withStack [.call (OpenEntry.name true) 1 (some ⟨64, OpenEntry.returnPC true⟩)]) := by
    rw [Thread.enterFn_stack (stack := []) _, entStr0]; rfl
  rw [entStr1] at call0
  obtain ⟨n1, hn1, hw1⟩ := ShellWalk.ofBlockStep (outer := []) (OpenEntry.lookup true) (show "__fdopen" ∈ fopenShellNames by decide)
    (fopenShellLocal (by decide) fdopenEntry (b := 0) rfl) call0 (Nat.le_refl _) (by simp)
  obtain ⟨FStr, bodyStr, hFStr, hbStr, rfl⟩ := Thread.enterFn_eq_some entStr0
  have hStrFunc : image.func "strchr" = some (Fn.strchr.ir place_strchr) := Image.func_of_entry strchrEntry
  rw [hStrFunc] at hFStr; cases hFStr
  have h0Str : (Fn.strchr.ir place_strchr).entry = 0 := rfl
  rw [h0Str] at hbStr
  have hLocStr := fopenShellLocal (by decide) strchrEntry hbStr
  have hTgtStr := shellHelpers_closed.closed "strchr" _ strchrEntry 0 bodyStr (by decide) hbStr
  obtain ⟨n2, hn2, uRetStr, hw2, retUStr, uMemStr, uLocStr⟩ :=
    ShellWalk.ofExecWithinClosed shellHelpers_closed execStr0 rfl (show shellHelpersP "strchr" 0 = true by decide) hTgtStr hLocStr
      [.call (OpenEntry.name true) 1 (some ⟨64, OpenEntry.returnPC true⟩)]
  have hPopStr : uRetStr.step image = .next (OpenEntry.verifyBlock true oStr.values oStr.store []) := by
    rw [retUStr.step, Thread.ret_call_of_accepts accepted, Thread.enter_of_func (OpenEntry.lookup true)]; rfl
  have savedMem : oStr.store = StackWords.save c (OpenEntry.searched c true) c.mem := by
    rw [memStr, StackWords.save_append, ModeSearch.savedShift c inner.toCall 6 (n := 10) (by decide) sp]
    change StackWords.save c [(7, word v 3), (8, Strchr.returnPC), (9, 114)] _ = _
    rw [regs0.bx]
  have result : word oStr.values 0 = ModeSearch.allowed := axStr
  have yes : ∃ w1, (OpenEntry.verifyBlock true oStr.values oStr.store []).blockStep image =
      .next (OpenEntry.nextBlock true w1 oStr.store []) ∧
      word w1 4 = word oStr.values 4 ∧ CalleeSavedKept oStr.values w1 := by
    rw [Thread.blockStep_enter (OpenEntry.lookup true)]
    simp only [↓reduceIte, Fn.__fdopen.b1_eval]
    unfold word at result; rw [result]
    simp only [BitVec.and_self, Refine.testFlags_ZF, show (ModeSearch.allowed == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func (OpenEntry.lookup true),
      OpenEntry.ir, Fn.__fdopen.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, rfl, CalleeSavedKept.refl _⟩
  obtain ⟨w1, b12, top1, keep1⟩ := yes
  obtain ⟨n3, hn3, hw3⟩ := ShellWalk.ofBlockStep (outer := []) (OpenEntry.lookup true) (show "__fdopen" ∈ fopenShellNames by decide)
    (fopenShellLocal (by decide) fdopenEntry (b := 1) rfl) b12 (Nat.le_refl _) (Nat.le_refl _)
  have regs1 : OpenEntry.Saved c true w1 := regs0.kept (retStr.2.2.trans keep1)
  have stack1 : word w1 4 = StackWords.slot c (5 : OpenEntry.Slot) := by
    rw [top1, retStr.2.1, sp]; unfold StackWords.slot; dsimp; bv_omega
  have wr := (StackWords.save_kept c (OpenEntry.searched c true) c.mem).writable (h.room.write 6 (by decide))
  have saveAt : Value.get 64 w1[4] - 8 = StackWords.slot c (6 : OpenEntry.Slot) := by
    change word w1 4 - 8 = _; rw [stack1]; unfold StackWords.slot; dsimp; bv_omega
  let mSrch := StackWords.save c (OpenEntry.searched c true) c.mem
  have b2step : ∃ w2, (OpenEntry.nextBlock true w1 mSrch []).blockStep image =
      .ofOption (Thread.enterFn image "malloc" w2 (OpenEntry.callMem c true) [OpenEntry.calledFrame true]) ∧
      OpenEntry.Live c true w2 := by
    rw [OpenEntry.callMem, OpenEntry.callSpills, StackWords.save_append,
      Thread.blockStep_enter (OpenEntry.lookup true)]
    simp only [↓reduceIte]
    rw [Fn.__fdopen.b2_eval, saveAt, image_code, ite_eq_left wr]
    exact ⟨_, rfl, ⟨rfl, rfl, regs1.bx, regs1.bp, regs1.r12, regs1.r13, regs1.r14, regs1.r15, regs1.ctrl⟩⟩
  obtain ⟨w2, b2m, live2⟩ := b2step
  have hMallocFunc : image.func "malloc" = some (Fn.malloc.ir place_malloc) := rfl
  have entM0 : ∃ uM0, Thread.enterFn image "malloc" w2 (OpenEntry.callMem c true) [OpenEntry.calledFrame true] = some uM0 := by
    rw [Thread.enterFn_of_func hMallocFunc]; exact ⟨_, rfl⟩
  obtain ⟨uM0, hentM0⟩ := entM0
  rw [hentM0] at b2m
  dsimp only [mSrch] at b2m
  rw [← savedMem] at b2m
  obtain ⟨n4, hn4, hw4⟩ := ShellWalk.ofBlockStep (outer := []) (OpenEntry.lookup true) (show "__fdopen" ∈ fopenShellNames by decide)
    (fopenShellLocal (by decide) fdopenEntry (b := 2) rfl) b2m (Nat.le_refl _) (by simp [Thread.enterFn_stack_eq hentM0])
  have hw0 := (((hw1.trans ((hw2.weakenStack (Nat.zero_le _)).trans (.succ uMemStr (Nat.zero_le _) uLocStr hPopStr (.zero _)))).trans hw3).trans hw4)
  have hlen0 : max 1 ((Fn.__fdopen.ir place___fdopen).counts 0).length ≤ 10 := by decide +kernel
  have hlen1 : max 1 ((Fn.__fdopen.ir place___fdopen).counts 1).length ≤ 2 := by decide +kernel
  have hlen2 : max 1 ((Fn.__fdopen.ir place___fdopen).counts 2).length ≤ 3 := by decide +kernel
  have entFd0 : Thread.enterFn image "__fdopen" c.args c.mem [] =
      some ⟨"__fdopen", 0, 0, ⟨c.args, Fn.__fdopen.b0 place___fdopen, c.mem⟩, []⟩ := by
    change Thread.enterFn image (OpenEntry.name true) _ _ _ = _
    rw [Thread.enterFn_of_func (OpenEntry.lookup true), Thread.enter_of_func (OpenEntry.lookup true)]; rfl
  have hDF : w2[22] = c.args[22] := by
    have hrun := Musl.Stdio.Direction.steps ⟨_, Nat.le_refl _, shellWalk_toSteps hw0⟩
      (Musl.Stdio.Direction.startFn (s := []) (by decide) trivial entFd0)
    exact Musl.Stdio.Direction.enterFnDF hentM0 hrun
  let s := Fopen.childFrame :: outer
  have hw := (hw0.append s).weakenStack (outer₂ := outer) (by simp [s])
  rw [Thread.enterFn_stack_eq hentM0] at hw
  simp only [List.nil_append, List.cons_append] at hw
  have entFd : Thread.enterFn image "__fdopen" c.args c.mem s =
      some ⟨"__fdopen", 0, 0, ⟨c.args, Fn.__fdopen.b0 place___fdopen, c.mem⟩, s⟩ := by
    rw [Thread.enterFn_stack (stack := []) s, entFd0]; rfl
  have hentM : Thread.enterFn image "malloc" w2 (OpenEntry.callMem c true) (OpenEntry.calledFrame true :: s) =
      some (uM0.withStack (OpenEntry.calledFrame true :: s)) := by
    rw [Thread.enterFn_stack (stack := [OpenEntry.calledFrame true]) (OpenEntry.calledFrame true :: s), hentM0]; rfl
  exact ⟨_, w2, uM0.withStack (OpenEntry.calledFrame true :: s), n1 + (n2 + 1) + n3 + n4,
    by dsimp only [OpenEntry.ir, OpenEntry.startBlock, OpenEntry.verifyBlock, OpenEntry.nextBlock] at hn1 hn3 hn4
       simp only [↓reduceIte, Nat.sub_zero] at hn1 hn3 hn4; change n2 ≤ 48 at hn2; omega,
    entFd, hentM, hw, live2, hDF⟩

/-- Leg 3a: `__fdopen` b3 (post-`malloc`) → `ReturnThread` → `Fopen.Child.resume` → `fopen` b11 (≤ 264 steps). -/
theorem shellWalk_fdopenAfterMalloc {o : Fdopen.Out} {v : Regs} {m : KernelData}
    (exec : ExecWithin image 263 (Fdopen.block 3 Fn.__fdopen.b3 v m []) o)
    (outer : List (Frame KernelData))
    (pop : Thread.ret image (Fopen.childFrame :: outer) o =
      .next (Fopen.block 11 Fn.fopen.b11 o.values o.store outer)) :
    ∃ n ≤ 264, ShellWalk outer n
      (Fdopen.block 3 Fn.__fdopen.b3 v m (Fopen.childFrame :: outer))
      (Fopen.block 11 Fn.fopen.b11 o.values o.store outer) := by
  have hLoc3 : ExpiryLocal code (Fn.__fdopen.b3 place___fdopen) :=
    fopenShellLocal (by decide) fdopenEntry (b := 3) rfl
  have hTgt3 := shellPostMalloc_closed.closed "__fdopen" _ fdopenEntry 3 _ (by decide) rfl
  obtain ⟨n, hn, uRet, hw, retU, uMem, uLoc⟩ :=
    ShellWalk.ofExecWithinClosed shellPostMalloc_closed exec rfl (show shellPostMallocP "__fdopen" 3 = true by decide) hTgt3 hLoc3
      (Fopen.childFrame :: outer)
  exact ⟨n + 1, by omega,
    (hw.weakenStack (by simp)).trans (.succ uMem (Nat.le_refl _) uLoc (retU.step.trans pop) (.zero _))⟩

/-- Leg 3b-opened: `fopen` b11 → `ReturnThread` (≤ 10 steps). -/
theorem shellWalk_fileReturn {o : Fopen.Out} {v : Regs} {m : KernelData}
    (exec : ExecWithin image 10 (Fopen.block 11 Fn.fopen.b11 v m []) o)
    (outer : List (Frame KernelData)) :
    ∃ n ≤ 10, ∃ u, ShellWalk outer n (Fopen.block 11 Fn.fopen.b11 v m outer) u ∧
      ReturnThread image outer o u ∧ u.fn ∈ fopenShellNames ∧ ExpiryLocal code u.cursor.body := by
  have hLoc11 : ExpiryLocal code (Fn.fopen.b11 place_fopen) :=
    fopenShellLocal (by decide) fopenEntry (b := 11) rfl
  have hTgt11 := shellTail_closed.closed "fopen" _ fopenEntry 11 _ (by decide) rfl
  exact ShellWalk.ofExecWithinClosed shellTail_closed exec rfl (show shellTailP "fopen" 11 = true by decide) hTgt11 hLoc11 outer

/-- Leg 3b-failed part 1: `fopen` b11 → `fopen` b17 (`closeSite`, ≤ 5 steps). -/
theorem shellWalk_closeRequest {v w : Regs} {m : KernelData}
    (steps : StepsLe image 5 (Fopen.block 11 Fn.fopen.b11 v m []) (Fopen.block 17 Fn.fopen.b17 w m []))
    (outer : List (Frame KernelData)) :
    ∃ n ≤ 5, ShellWalk outer n (Fopen.block 11 Fn.fopen.b11 v m outer) (Fopen.block 17 Fn.fopen.b17 w m outer) := by
  obtain ⟨n, hn, hsteps⟩ := steps
  have hLoc11 : ExpiryLocal code (Fn.fopen.b11 place_fopen) :=
    fopenShellLocal (by decide) fopenEntry (b := 11) rfl
  have hTgt11 := shellTail_closed.closed "fopen" _ fopenEntry 11 _ (by decide) rfl
  obtain ⟨hw0, _, _, _⟩ := ShellWalk.ofClosedNil shellTail_closed hsteps (show shellTailP "fopen" 11 = true by decide) hTgt11 hLoc11
    (fun _ h => by cases h)
  have hw := hw0.append outer
  simp only [List.nil_append] at hw
  exact ⟨n, hn, hw⟩

/-- Leg 3b-failed part 2: `fopen` b18 → `ReturnThread` (≤ 8 steps). -/
theorem shellWalk_closeReturn {o : Fopen.Out} {v : Regs} {m : KernelData}
    (exec : ExecWithin image 8 (Fopen.block 18 Fn.fopen.b18 v m []) o)
    (outer : List (Frame KernelData)) :
    ∃ n ≤ 8, ∃ u, ShellWalk outer n (Fopen.block 18 Fn.fopen.b18 v m outer) u ∧
      ReturnThread image outer o u ∧ u.fn ∈ fopenShellNames ∧ ExpiryLocal code u.cursor.body := by
  have hLoc18 : ExpiryLocal code (Fn.fopen.b18 place_fopen) :=
    fopenShellLocal (by decide) fopenEntry (b := 18) rfl
  have hTgt18 := shellTail_closed.closed "fopen" _ fopenEntry 18 _ (by decide) rfl
  exact ShellWalk.ofExecWithinClosed shellTail_closed exec rfl (show shellTailP "fopen" 18 = true by decide) hTgt18 hLoc18 outer

/-! ### 9. Inline syscall runner (`inlineSyscallToCut`) -/

private theorem shellTimersTrans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht ha _ ih => exact .expire tm hf ht ha (ih h2)

/-- Execute one inline syscall (`openSite` or `closeSite`) inside `fopenShellNames`:
    1 step to enter the kernel, 1 step for the reply, plus live `armedCount` for
    any timer expiries before or during the pending call. Commutes `TimersExpired`
    past `PhaseChanged` automatically. -/
theorem inlineSyscallToCut {l ds x outer stop b f F site cont m0 raw q0 y0 acc0} {t0 : Thread KernelData}
    (hmem : f ∈ fopenShellNames)
    (hsite : SysCall image f F site cont)
    (htfn : t0.fn = f)
    (hstep : ∀ k, (t0.withStore k).step image = .kernel raw k (.block f site cont outer))
    (_htStore : t0.cursor.store = m0)
    (inside0 : AllocatorInterior l instrs ds x outer q0 y0)
    (log0 : NativeReplies l ds q0 acc0)
    (ag0 : Agrees instrs.lifting y0)
    (run0 : Running y0 l.tid (t0.withStore y0.machine.external))
    (only0 : OnlyTask y0.machine l.tid)
    (phys0 : Calls.AllocatorReplies.PhysicalFacts l y0.machine)
    (kern0 : KernelFacts l y0.machine)
    (exp0 : TimersExpired m0 y0.machine.external)
    (rawNumber : (callNumber raw).toNat ≠ 0 ∧ (callNumber raw).toNat ≠ 19)
    (onPending : ∀ {q y regs kPre},
      q0 <+: q →
      AllocatorInterior l instrs ds x outer q y →
      NativeReplies l ds q acc0 →
      OrdinaryTravel.NoEntry l q0 q →
      Agrees instrs.lifting y →
      PendingCall y l.tid f site cont outer regs →
      OnlyTask y.machine l.tid →
      y.machine.RIP = Machine.syscallEntry →
      callNumber regs = callNumber raw →
      (∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = raw[i]) →
      TimersExpired m0 kPre →
      PhaseChanged kPre y.machine.external l.tid →
      Calls.AllocatorReplies.PhysicalFacts l y.machine →
      KernelFacts l y.machine →
      (∃ answers z, (linuxUserVM image instrs.knows).step y (.reply answers) = .next z []) ∧
      ∀ answers,
        (linuxUserVM image instrs.knows).step y (.reply answers) = .reject ∨
        ∃ z, (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] ∧
          Observed l y.machine (.reply answers) ∧
          armedCount z.machine.external ≤ armedCount y.machine.external ∧
          IndexedToCut l .tokenizerBack stop (q ++ [.reply answers]) z.machine
            (b + armedCount z.machine.external))
    (rawCalls : ∀ {y : State image} {regs kPre},
      PendingCall y l.tid f site cont outer regs →
      callNumber regs = callNumber raw →
      (∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = raw[i]) →
      TimersExpired m0 kPre →
      PhaseChanged kPre y.machine.external l.tid →
      CallArgsOk y.machine (callNumber regs).toNat (callArguments regs)) :
    IndexedToCut l .tokenizerBack stop q0 y0.machine (b + (2 + armedCount y0.machine.external)) := by
  -- Pending-state loop: budget `b + (1 + armedCount y.machine.external)`.
  have pendingLoop : ∀ (arm : Nat) {q y regs kPre},
      arm = armedCount y.machine.external →
      q0 <+: q →
      AllocatorInterior l instrs ds x outer q y →
      NativeReplies l ds q acc0 →
      OrdinaryTravel.NoEntry l q0 q →
      Agrees instrs.lifting y →
      PendingCall y l.tid f site cont outer regs →
      OnlyTask y.machine l.tid →
      y.machine.RIP = Machine.syscallEntry →
      callNumber regs = callNumber raw →
      (∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = raw[i]) →
      TimersExpired m0 kPre →
      PhaseChanged kPre y.machine.external l.tid →
      Calls.AllocatorReplies.PhysicalFacts l y.machine →
      KernelFacts l y.machine →
      IndexedToCut l .tokenizerBack stop q y.machine (b + (1 + arm)) := by
    intro arm
    induction arm using Nat.strongRecOn with
    | ind arm ih =>
      intro q y regs kPre harm hpref inside log noE ag pend only ripEq numEq liveEq hExp hPh phys kern
      have hAdv : Advance y.machine := by
        obtain ⟨⟨ans0, z0, go0⟩, _⟩ :=
          onPending hpref inside log noE ag pend only ripEq numEq liveEq hExp hPh phys kern
        exact advanceOfProductive (step_next go0).1 rfl
      have hNotRet (d : Decision) : ¬ AllocatorRetDecision l outer y d := notRetOfPending pend
      have hZombies : NoExternalZombie y.machine.external := by
        obtain ⟨_, _, one, _, _⟩ := kern.staged; exact one.zombies
      have hStep {q'} (hpref' : q0 <+: q') (inside' : AllocatorInterior l instrs ds x outer q' y)
          (log' : NativeReplies l ds q' acc0) (noE' : OrdinaryTravel.NoEntry l q0 q') (d : Decision)
            (passive : NoOutsidePipeActions d) :
          Engine.step P y.machine d = .reject ∨
          (∃ tid, d = .schedule tid ∧ (linuxUserVM image instrs.knows).step y d = .next y []) ∨
          ∃ y' c', (linuxUserVM image instrs.knows).step y d = .next y' [] ∧
            Observed l y.machine d ∧ c' < 1 + arm ∧
            IndexedToCut l .tokenizerBack stop (q' ++ [d]) y'.machine (b + c') := by
        have hNotPub' : ¬ publicAt l q' := MallocReach.noPublic (by rw [inside'.physical.2, ripEq]; exact MallocReach.kernelEntryOrdinary)
        obtain ⟨_, replies⟩ :=
          onPending hpref' inside' log' noE' ag pend only ripEq numEq liveEq hExp hPh phys kern
        rcases pend.any ag d with rej | ⟨rfl, sched⟩ | ⟨answers, rfl⟩ | ⟨file, answers, rfl, _⟩ |
          ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr (.inl ⟨l.tid, rfl, sched⟩)
        · rcases replies answers with rej | ⟨z, go, obs, armLe, sub⟩
          · exact .inl (step_reject.mp rej)
          · exact .inr (.inr ⟨z, armedCount z.machine.external, go, obs, by omega, sub⟩)
        · rcases ag.trigger_every file answers with bad | ⟨opened, st, dl, tm, found, targ, armed, go, spent⟩
          · exact .inl (step_reject.mp bad)
          · obtain ⟨phys', kern'⟩ := shellPhysicalAndKernel_trigger phys kern found targ armed
            have hPhFiles : y.machine.external.openFiles = kPre.openFiles := by
              obtain ⟨_, _, _, _, _, hExt⟩ := hPh; rw [hExt]; rfl
            have hExp' : TimersExpired m0 (expiredKernel kPre file st dl tm) :=
              hExp.appendExpiry tm (hPhFiles ▸ found) targ armed
            have hPh' : PhaseChanged (expiredKernel kPre file st dl tm)
                (expiredState y file st dl tm).machine.external l.tid :=
              phaseChanged_expiredKernel hPh file st dl tm
            have insideNext := inside'.step (hNotRet (.trigger file answers)) go
            have logNext : NativeReplies l ds (q' ++ [.trigger file answers]) acc0 := by
              simpa [replyAfter] using log'.step (.trigger file answers)
            have noENext := noEntryStep hpref' noE' hNotPub' (d := .trigger file answers)
            have rec_ := ih (armedCount (expiredState y file st dl tm).machine.external) (by change _ < _; omega)
              rfl (hpref'.trans (List.prefix_append _ _)) insideNext logNext noENext
              (ag.expired file st dl tm) (pend.expired file st dl tm)
              (onlyTask_expiredKernel only file st dl tm) ripEq numEq liveEq hExp' hPh' phys' kern'
            exact .inr (.inr ⟨_, _, go, ⟨by intro _ h; simp [Composition.callAt] at h, by intro _ h; simp [Composition.decodeAt] at h⟩, by change _ < _; omega, rec_⟩)
        · exact .inl (engine_reap_noExternalZombie pid hZombies)
        · exact .inl (engine_network_absent id event (kern.socketAbsent id))
        · exact passive.elim
      have hGame : ToCut l stop y.machine (b + (1 + arm)) := by
        rw [show b + (1 + arm) = (b + arm) + 1 by omega]
        apply ToCut.turn phys.safe hAdv
          (facts := StateFacts.of_pendingCall_other pend (by rw [numEq]; exact rawNumber)
            (rawCalls pend numEq liveEq hExp hPh))
        intro d passive
        rcases hStep hpref inside log noE d passive with rej | ⟨tid, rfl, go⟩ | ⟨y', c', go, obs, lt, sub⟩
        · exact .inl (.inl rej)
        · exact .inl (.inr ⟨tid, rfl, (step_next go).1⟩)
        · exact .inr ⟨y'.machine, (step_next go).1, obs, sub.game.weaken (by omega)⟩
      have hSitesFrom : SitesFrom l .tokenizerBack q := by
        intro tail
        induction tail generalizing q hpref inside log noE with
        | nil => intro _; exact .inl (by simpa only [List.append_nil] using MallocReach.ordinarySites (by rw [inside.physical.2, ripEq]; exact MallocReach.kernelEntryOrdinary))
        | cons d rest ihtail =>
          intro exhausted
          have restEx : (Ladder.trace P l.initial ((q ++ [d]) ++ rest)).ending = .exhausted := by
            simpa only [List.append_assoc, List.singleton_append] using exhausted
          have hNotPub' : ¬ publicAt l q := MallocReach.noPublic (by rw [inside.physical.2, ripEq]; exact MallocReach.kernelEntryOrdinary)
          have hCovered : SiteFacts l ((q ++ [d]) ++ rest) ∨ ∃ front more, rest = front ++ more ∧
              SiteBoundary l .tokenizerBack ((q ++ [d]) ++ front) := by
            rcases hStep hpref inside log noE d (passive_of_exhausted P l.initial _ exhausted d (by simp)) with rej | ⟨tid, rfl, go⟩ | ⟨y', c', go, _, _, sub⟩
            · obtain ⟨_, _, acc_, _⟩ := prefixSuccessor exhausted
              rw [inside.physical.2, rej] at acc_; cases acc_
            · have inside' := inside.step (hNotRet (.schedule tid)) go
              have log' : NativeReplies l ds (q ++ [.schedule tid]) acc0 := by
                simpa [replyAfter] using log.step (.schedule tid)
              have noE' := noEntryStep hpref noE hNotPub' (d := .schedule tid)
              exact ihtail (hpref.trans (List.prefix_append _ _)) inside' log' noE' restEx
            · exact sub.sites rest restEx
          rcases hCovered with facts | ⟨front, more, rfl, bnd⟩
          · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
          · exact .inr ⟨d :: front, more, rfl, by simpa only [List.append_assoc, List.singleton_append] using bnd⟩
      exact ⟨hGame, hSitesFrom⟩
  -- User-state loop before entering the syscall: budget `b + (2 + armedCount y.machine.external)`.
  have userLoop : ∀ (arm : Nat) {q y},
      arm = armedCount y.machine.external →
      q0 <+: q →
      AllocatorInterior l instrs ds x outer q y →
      NativeReplies l ds q acc0 →
      OrdinaryTravel.NoEntry l q0 q →
      Agrees instrs.lifting y →
      Running y l.tid (t0.withStore y.machine.external) →
      OnlyTask y.machine l.tid →
      TimersExpired m0 y.machine.external →
      Calls.AllocatorReplies.PhysicalFacts l y.machine →
      KernelFacts l y.machine →
      IndexedToCut l .tokenizerBack stop q y.machine (b + (2 + arm)) := by
    intro arm
    induction arm using Nat.strongRecOn with
    | ind arm ih =>
      intro q y harm hpref inside log noE ag run only hExp phys kern
      have htk : (t0.withStore y.machine.external).step image =
          .kernel raw y.machine.external (.block f site cont outer) := hstep y.machine.external
      have htmem : (t0.withStore y.machine.external).fn ∈ fopenShellNames := htfn ▸ hmem
      obtain ⟨_, accepted, _⟩ := ag.run_call instrs run htk hsite {}
      have hAdv : Advance y.machine := advanceOfProductive (step_next accepted).1 rfl
      have hNotRet (d : Decision) : ¬ AllocatorRetDecision l outer y d := notRetOfKernel run htk
      have hZombies : NoExternalZombie y.machine.external := by
        obtain ⟨_, _, one, _, _⟩ := kern.staged; exact one.zombies
      have hObsRun (i : StepInputs) : Observed l y.machine (.run i) :=
        fopenShellObserved ag run htmem (fun _ _ _ => by rw [htk]; simp)
      have hStep {q'} (hpref' : q0 <+: q') (inside' : AllocatorInterior l instrs ds x outer q' y)
          (log' : NativeReplies l ds q' acc0) (noE' : OrdinaryTravel.NoEntry l q0 q') (d : Decision)
            (passive : NoOutsidePipeActions d) :
          Engine.step P y.machine d = .reject ∨
          (∃ tid, d = .schedule tid ∧ (linuxUserVM image instrs.knows).step y d = .next y []) ∨
          ∃ y' c', (linuxUserVM image instrs.knows).step y d = .next y' [] ∧
            Observed l y.machine d ∧ c' < 2 + arm ∧
            IndexedToCut l .tokenizerBack stop (q' ++ [d]) y'.machine (b + c') := by
        have hNotPub' : ¬ publicAt l q' := fopenShellNotPublic_of_running inside'.physical.2 ag run htmem
        rcases ag.lone_call instrs run only htk hsite d with rej | ⟨rfl, sched⟩ |
          ⟨i, y', rfl, go, ag', only', ph, regs, pend, numEq, liveEq⟩ | ⟨file, answers, rfl, _⟩ |
          ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr (.inl ⟨l.tid, rfl, sched⟩)
        · have ripP : y'.machine.RIP = Machine.syscallEntry := pendingRIP_of_run_call ag run htk hsite go
          obtain ⟨t', e', ft', pe', _⟩ := pend.entry
          have phys' := phys.phase run.current ph ⟨t', ft', .inr ⟨e', pe'⟩⟩
          have kern' := shellKernelPhase kern run.current ph
          have armEq : armedCount y'.machine.external = armedCount y.machine.external := ph.armedCount
          have insideNext := inside'.step (hNotRet (.run i)) go
          have logNext : NativeReplies l ds (q' ++ [.run i]) acc0 := by
            simpa [replyAfter] using log'.step (.run i)
          have noENext := noEntryStep hpref' noE' hNotPub' (d := .run i)
          have rec_ := pendingLoop (armedCount y'.machine.external) rfl
            (hpref'.trans (List.prefix_append _ _)) insideNext logNext noENext ag' pend only' ripP
            numEq liveEq hExp ph phys' kern'
          exact .inr (.inr ⟨y', 1 + armedCount y'.machine.external, go, hObsRun i, by omega, rec_⟩)
        · rcases ag.trigger_every file answers with bad | ⟨opened, st, dl, tm, found, targ, armed, go, spent⟩
          · exact .inl (step_reject.mp bad)
          · obtain ⟨phys', kern'⟩ := shellPhysicalAndKernel_trigger phys kern found targ armed
            have hExp' : TimersExpired m0 (expiredState y file st dl tm).machine.external :=
              hExp.appendExpiry tm found targ armed
            have insideNext := inside'.step (hNotRet (.trigger file answers)) go
            have logNext : NativeReplies l ds (q' ++ [.trigger file answers]) acc0 := by
              simpa [replyAfter] using log'.step (.trigger file answers)
            have noENext := noEntryStep hpref' noE' hNotPub' (d := .trigger file answers)
            have rec_ := ih (armedCount (expiredState y file st dl tm).machine.external)
              (by change _ < _; omega) rfl (hpref'.trans (List.prefix_append _ _))
              insideNext logNext noENext (ag.expired file st dl tm) (run.expired file st dl tm)
              (onlyTask_expiredKernel only file st dl tm) hExp' phys' kern'
            exact .inr (.inr ⟨_, _, go, ⟨by intro _ h; simp [Composition.callAt] at h, by intro _ h; simp [Composition.decodeAt] at h⟩, by change _ < _; omega, rec_⟩)
        · exact .inl (engine_reap_noExternalZombie pid hZombies)
        · exact .inl (engine_network_absent id event (kern.socketAbsent id))
        · exact passive.elim
      have hGame : ToCut l stop y.machine (b + (2 + arm)) := by
        rw [show b + (2 + arm) = (b + (1 + arm)) + 1 by omega]
        apply ToCut.turn phys.safe hAdv (facts := StateFacts.of_running ag run)
        intro d passive
        rcases hStep hpref inside log noE d passive with rej | ⟨tid, rfl, go⟩ | ⟨y', c', go, obs, lt, sub⟩
        · exact .inl (.inl rej)
        · exact .inl (.inr ⟨tid, rfl, (step_next go).1⟩)
        · exact .inr ⟨y'.machine, (step_next go).1, obs, sub.game.weaken (by omega)⟩
      have hSitesFrom : SitesFrom l .tokenizerBack q := by
        intro tail
        induction tail generalizing q hpref inside log noE with
        | nil => intro _; exact .inl (by simpa only [List.append_nil] using fopenShellSites_of_running inside.physical.2 ag run htmem)
        | cons d rest ihtail =>
          intro exhausted
          have restEx : (Ladder.trace P l.initial ((q ++ [d]) ++ rest)).ending = .exhausted := by
            simpa only [List.append_assoc, List.singleton_append] using exhausted
          have hNotPub' : ¬ publicAt l q := fopenShellNotPublic_of_running inside.physical.2 ag run htmem
          have hCovered : SiteFacts l ((q ++ [d]) ++ rest) ∨ ∃ front more, rest = front ++ more ∧
              SiteBoundary l .tokenizerBack ((q ++ [d]) ++ front) := by
            rcases hStep hpref inside log noE d (passive_of_exhausted P l.initial _ exhausted d (by simp)) with rej | ⟨tid, rfl, go⟩ | ⟨y', c', go, _, _, sub⟩
            · obtain ⟨_, _, acc_, _⟩ := prefixSuccessor exhausted
              rw [inside.physical.2, rej] at acc_; cases acc_
            · have inside' := inside.step (hNotRet (.schedule tid)) go
              have log' : NativeReplies l ds (q ++ [.schedule tid]) acc0 := by
                simpa [replyAfter] using log.step (.schedule tid)
              have noE' := noEntryStep hpref noE hNotPub' (d := .schedule tid)
              exact ihtail (hpref.trans (List.prefix_append _ _)) inside' log' noE' restEx
            · exact sub.sites rest restEx
          rcases hCovered with facts | ⟨front, more, rfl, bnd⟩
          · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
          · exact .inr ⟨d :: front, more, rfl, by simpa only [List.append_assoc, List.singleton_append] using bnd⟩
      exact ⟨hGame, hSitesFrom⟩
  exact userLoop (armedCount y0.machine.external) rfl (List.prefix_refl q0) inside0 log0
    (fun _ lo _ lt => by have := lo.length_le; omega) ag0 run0 only0 exp0 phys0 kern0

/-! ### 10. Final `RET` runner (`shellReturnToCut`) -/

/-- Execute the final `RET` of `fopen` from a `ReturnThread` in `fopenShellNames`,
    handling `.schedule` and `.trigger` (via `CallReturn.returnedAfterExpiries`)
    before handing the post-RET state to the caller's `resume` continuation. -/
theorem shellReturnToCut {l ds x outer stop b q0 y0 acc0 u0 o0}
    (hmem : u0.fn ∈ fopenShellNames)
    (hloc : ExpiryLocal code u0.cursor.body)
    (hret0 : ReturnThread image outer o0 u0)
    (inside0 : AllocatorInterior l instrs ds x outer q0 y0)
    (log0 : NativeReplies l ds q0 acc0)
    (ag0 : Agrees instrs.lifting y0)
    (run0 : Running y0 l.tid u0)
    (only0 : OnlyTask y0.machine l.tid)
    (phys0 : Calls.AllocatorReplies.PhysicalFacts l y0.machine)
    (kern0 : KernelFacts l y0.machine)
    (onRet : ∀ {q z u m},
      q0 <+: q →
      TimersExpired o0.store m →
      AllocatorInterior l instrs ds x outer q z →
      NativeReplies l ds q acc0 →
      OrdinaryTravel.NoEntry l q0 q →
      Agrees instrs.lifting z →
      Running z l.tid u →
      ReturnThread image outer { o0 with store := m } u →
      ∃ v, Thread.ret image outer { o0 with store := m } = .next v ∧
        ∀ i y1, (linuxUserVM image instrs.knows).step z (.run i) = .next y1 [] →
          Agrees instrs.lifting y1 → Running y1 l.tid v → OnlyTask y1.machine l.tid →
          (Ladder.trace P l.initial (q ++ [.run i])).ending = .exhausted →
          atPrefix l (q ++ [.run i]) = y1.machine →
          m = y1.machine.external →
          Calls.AllocatorReplies.PhysicalFacts l y1.machine →
          KernelFacts l y1.machine →
          OrdinaryTravel.NoEntry l q0 (q ++ [.run i]) →
          IndexedToCut l .tokenizerBack stop (q ++ [.run i]) y1.machine b) :
    IndexedToCut l .tokenizerBack stop q0 y0.machine (b + (1 + armedCount y0.machine.external)) := by
  have loop : ∀ (arm : Nat) {q z u m},
      arm = armedCount z.machine.external →
      q0 <+: q →
      TimersExpired o0.store m →
      u.fn ∈ fopenShellNames →
      ExpiryLocal code u.cursor.body →
      ReturnThread image outer { o0 with store := m } u →
      AllocatorInterior l instrs ds x outer q z →
      NativeReplies l ds q acc0 →
      OrdinaryTravel.NoEntry l q0 q →
      Agrees instrs.lifting z →
      Running z l.tid u →
      OnlyTask z.machine l.tid →
      Calls.AllocatorReplies.PhysicalFacts l z.machine →
      KernelFacts l z.machine →
      IndexedToCut l .tokenizerBack stop q z.machine (b + (1 + arm)) := by
    intro arm
    induction arm using Nat.strongRecOn with
    | ind arm ih =>
      intro q z u m harm hpref hExp humem huloc hret inside log noE ag run only phys kern
      have hZombies : NoExternalZombie z.machine.external := by
        obtain ⟨_, _, one, _, _⟩ := kern.staged; exact one.zombies
      have hAdv : Advance z.machine := by
        obtain ⟨v0, hpop0, _⟩ := onRet hpref hExp inside log noE ag run hret
        obtain ⟨_, accepted, _⟩ := instrs.run_step (hret.step.trans hpop0) ag run {}
        exact advanceOfProductive (step_next accepted).1 rfl
      have hTurn {q'} (hpref' : q0 <+: q') (inside' : AllocatorInterior l instrs ds x outer q' z)
          (log' : NativeReplies l ds q' acc0) (noE' : OrdinaryTravel.NoEntry l q0 q') (d : Decision)
            (passive : NoOutsidePipeActions d) :
          Engine.step P z.machine d = .reject ∨
          (∃ tid, d = .schedule tid ∧ (linuxUserVM image instrs.knows).step z d = .next z []) ∨
          ∃ z' c', (linuxUserVM image instrs.knows).step z d = .next z' [] ∧
            Observed l z.machine d ∧ c' < 1 + arm ∧
            IndexedToCut l .tokenizerBack stop (q' ++ [d]) z'.machine (b + c') := by
        have hNotPub' : ¬ publicAt l q' := fopenShellNotPublic_of_running inside'.physical.2 ag run humem
        obtain ⟨v, hpop, hnext⟩ := onRet hpref' hExp inside' log' noE' ag run hret
        have hstep : u.step image = .next v := hret.step.trans hpop
        have hObsRun (i : StepInputs) : Observed l z.machine (.run i) :=
          fopenShellObserved ag run humem (fun _ _ _ => by rw [hstep]; simp)
        rcases ag.lone_running instrs run only hstep d with rej | ⟨rfl, sched⟩ |
          ⟨i, y1, rfl, go, run1, ag1, only1, _⟩ | ⟨file, answers, rfl, _⟩ |
          ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr (.inl ⟨l.tid, rfl, sched⟩)
        · have forms := BodyKeeps.cursorOfBlocks (running_relation ag run).boundary
            (fun _ found => fopenShellWrites humem found)
          have phys1 := phys.instruction forms ag run ag1 run1 hstep
          have storeEq := thread_step_store hstep
          have pagesEq := threadNextPage hstep
          rw [(running_relation ag run).store, (running_relation ag1 run1).store] at storeEq pagesEq
          have kern1 := shellKernelBacking kern storeEq pagesEq phys1.apart
          obtain ⟨ex1, at1⟩ := rowPrefixNext inside'.physical.1 (inside'.physical.2.symm ▸ (step_next go).1)
          have hStore1 : m = y1.machine.external :=
            (LinuxUserProofs.VM.ret_store hpop).symm.trans (running_relation ag1 run1).store
          have noE1 := noEntryStep hpref' noE' hNotPub' (d := .run i)
          have sub := hnext i y1 go ag1 run1 only1 ex1 at1 hStore1 phys1 kern1 noE1
          exact .inr (.inr ⟨y1, 0, go, hObsRun i, by omega, by simpa using sub⟩)
        · rcases ag.trigger_every file answers with bad | ⟨opened, st, dl, tm, found, targ, armed, go, spent⟩
          · exact .inl (step_reject.mp bad)
          · obtain ⟨phys', kern'⟩ := shellPhysicalAndKernel_trigger phys kern found targ armed
            have hStoreZ : u.cursor.store = z.machine.external := (running_relation ag run).store
            have hExp1 : TimersExpired u.cursor.store (expiredKernel z.machine.external file st dl tm) := by
              rw [hStoreZ]; exact .expire tm found targ armed (.refl _)
            obtain ⟨m', hMore, hret'⟩ := CallReturn.returnedAfterExpiries hret huloc hExp1
            have hExp' : TimersExpired o0.store m' := shellTimersTrans hExp hMore
            have insideNext := inside'.step (notRetOfNonRun (fun i h => by cases h)) go
            have logNext : NativeReplies l ds (q' ++ [.trigger file answers]) acc0 := by
              simpa [replyAfter] using log'.step (.trigger file answers)
            have noENext := noEntryStep hpref' noE' hNotPub' (d := .trigger file answers)
            have humem' : (u.withStore (expiredKernel z.machine.external file st dl tm)).fn ∈ fopenShellNames := humem
            have huloc' : ExpiryLocal code (u.withStore (expiredKernel z.machine.external file st dl tm)).cursor.body := huloc
            have rec_ := ih (armedCount (expiredState z file st dl tm).machine.external)
              (by change _ < _; omega) rfl (hpref'.trans (List.prefix_append _ _)) hExp'
              humem' huloc' hret' insideNext logNext noENext
              (ag.expired file st dl tm) (run.expired file st dl tm)
              (onlyTask_expiredKernel only file st dl tm) phys' kern'
            exact .inr (.inr ⟨_, _, go, ⟨by intro _ h; simp [Composition.callAt] at h, by intro _ h; simp [Composition.decodeAt] at h⟩, by change _ < _; omega, rec_⟩)
        · exact .inl (engine_reap_noExternalZombie pid hZombies)
        · exact .inl (engine_network_absent id event (kern.socketAbsent id))
        · exact passive.elim
      have hGame : ToCut l stop z.machine (b + (1 + arm)) := by
        rw [show b + (1 + arm) = (b + arm) + 1 by omega]
        apply ToCut.turn phys.safe hAdv (facts := StateFacts.of_running ag run)
        intro d passive
        rcases hTurn hpref inside log noE d passive with rej | ⟨tid, rfl, go⟩ | ⟨z', c', go, obs, lt, sub⟩
        · exact .inl (.inl rej)
        · exact .inl (.inr ⟨tid, rfl, (step_next go).1⟩)
        · exact .inr ⟨z'.machine, (step_next go).1, obs, sub.game.weaken (by omega)⟩
      have hSitesFrom : SitesFrom l .tokenizerBack q := by
        intro tail
        induction tail generalizing q hpref inside log noE with
        | nil => intro _; exact .inl (by simpa only [List.append_nil] using fopenShellSites_of_running inside.physical.2 ag run humem)
        | cons d rest ihtail =>
          intro exhausted
          have restEx : (Ladder.trace P l.initial ((q ++ [d]) ++ rest)).ending = .exhausted := by
            simpa only [List.append_assoc, List.singleton_append] using exhausted
          have hNotPub' : ¬ publicAt l q := fopenShellNotPublic_of_running inside.physical.2 ag run humem
          have hCovered : SiteFacts l ((q ++ [d]) ++ rest) ∨ ∃ front more, rest = front ++ more ∧
              SiteBoundary l .tokenizerBack ((q ++ [d]) ++ front) := by
            rcases hTurn hpref inside log noE d (passive_of_exhausted P l.initial _ exhausted d (by simp)) with rej | ⟨tid, rfl, go⟩ | ⟨z', c', go, _, _, sub⟩
            · obtain ⟨_, _, acc_, _⟩ := prefixSuccessor exhausted
              rw [inside.physical.2, rej] at acc_; cases acc_
            · have inside' := inside.step (notRetOfNonRun (fun i h => by cases h)) go
              have log' : NativeReplies l ds (q ++ [.schedule tid]) acc0 := by
                simpa [replyAfter] using log.step (.schedule tid)
              have noE' := noEntryStep hpref noE hNotPub' (d := .schedule tid)
              exact ihtail (hpref.trans (List.prefix_append _ _)) inside' log' noE' restEx
            · exact sub.sites rest restEx
          rcases hCovered with facts | ⟨front, more, rfl, bnd⟩
          · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
          · exact .inr ⟨d :: front, more, rfl, by simpa only [List.append_assoc, List.singleton_append] using bnd⟩
      exact ⟨hGame, hSitesFrom⟩
  exact loop (armedCount y0.machine.external) rfl (List.prefix_refl q0) (.refl _)
    hmem hloc hret0 inside0 log0 (fun _ lo _ lt => by have := lo.length_le; omega)
    ag0 run0 only0 phys0 kern0

end ProvableZdr.Llama2c.Parts.Tokenizer.TokenizerFopen
