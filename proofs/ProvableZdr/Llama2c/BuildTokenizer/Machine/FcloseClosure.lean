import ProvableZdr.Llama2c.Certificates.FileReader.Registered
import ProvableZdr.Llama2c.Certificates.FileReader.Restrict
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Free
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocReach
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainExpiry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Instruction
import ProvableZdr.Llama2c.BuildTokenizer.Machine.CloseSpan
import ProvableZdr.Mallocng.ScratchDepth.Interior.ExpiredResidual
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeErrnoLocation
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeSyscallRet
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeLock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeUnlock
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeFree
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.DecodeLibcFree

/-! Closure, write-form, decode, locality, and straight-line span infrastructure
    for `build_tokenizer`'s `fclose` interior:

    1. **`stdioCloseClosure`**: 4-function heap-excluding closure of
       `__stdio_close` (`["__aio_close", "__errno_location", "__stdio_close",
       "__syscall_ret"]`), restricted from `File.Registered.fileRegistered_all`,
       paired with `stdioCloseCert`, `stdioCloseClosure_excludesHeap`,
       `stdioCloseClosure_sites`, `stdioCloseWrites`, and `stdioCloseObserved`.
    2. **Straight-line `fclose` helper blocks (`FcloseStraightBlock` /
       `FcloseNonFreeBlock`)**: exact 35 executed blocks of `fclose`, `fflush`,
       `__unlist_locked_file`, `__ofl_lock`, `__ofl_unlock`, `__lock` (b0,b3),
       `__unlock` (b0,b1), `free` (b0), and `__libc_free` (b0,b38) — zero LOCK
       or HLT instructions — with `straightLocalAt`, `straightCursor`,
       `straightDecoded`, `straightObserved`, `straightSiteFacts`,
       `straightNotBack`, and `straightNonFreeOrdinary`.
    3. **`StepsAll` + `straightWalk`**: timer-aware `LocalExpiry.Span` runner
       for any straight-line `StepsN` walk through `FcloseNonFreeBlock`,
       commuting timer expiries via `LocalPrefix.expiredPath` and preserving
       `PhysicalFacts`, `KernelFacts`, `OutsidePrefix`, and `WalkReceipts.gap`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs Composition.Concrete
open Composition.CallLegs.LocalExpiry
open Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Musl.Stdio.Interior Img
open Certificates.FileReader.Closure Certificates.FileReader.Registered Certificates.FileReader.Restrict

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ### 1. The 4-function `__stdio_close` closure (`stdioCloseClosure`) -/

def stdioCloseClosureNames : List Sym := [
  "__aio_close",
  "__errno_location",
  "__stdio_close",
  "__syscall_ret"
]

def stdioCloseMember (f : Sym) : Prop := f ∈ stdioCloseClosureNames

def stdioCloseInBool (f : Sym) : Bool := stdioCloseClosureNames.contains f

private theorem stdioCloseInBool_sound (g : Sym) (h : stdioCloseInBool g = true) :
    stdioCloseMember g := by
  simpa [stdioCloseInBool, stdioCloseMember] using h

def stdioCloseCount : Sym → Nat
  | "__aio_close" => 1
  | "__errno_location" => 1
  | "__stdio_close" => 5
  | "__syscall_ret" => 4
  | _ => 0

theorem stdioCloseCount_pos_iff (f : Sym) : 0 < stdioCloseCount f ↔ stdioCloseMember f := by
  unfold stdioCloseCount
  split <;> simp_all [stdioCloseMember, stdioCloseClosureNames]

local macro "restrict_stdio_close" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact registeredFor_restrict (Nat.le_refl _) (fun _ => rfl)
    (callsClosed_entry_of_check
      (e₀ := ⟨$fn, $place⟩)
      (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
        (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
      stdioCloseInBool_sound ($past $place) (by decide +kernel))
    (fileRegistered_all $sym (by decide +kernel)))

theorem stdioCloseRegistered :
    ∀ f, stdioCloseMember f → RegisteredFor fileDepth fileMaxDepth stdioCloseMember f := by
  intro f hf
  simp only [stdioCloseMember, stdioCloseClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · restrict_stdio_close "__aio_close" Fn.__aio_close.fn place___aio_close Fn.__aio_close.blocks_past
  · restrict_stdio_close "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · restrict_stdio_close "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.blocks_past
  · restrict_stdio_close "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past

noncomputable def stdioCloseClosureNamesRec : ClosureNames where
  names := stdioCloseClosureNames
  member := stdioCloseMember
  names_mem _ := Iff.rfl
  depthAt := fileDepth
  maxDepth := fileMaxDepth
  maxDepthImage := fileMaxDepth_image
  registered := stdioCloseRegistered

private def stdioCloseOffsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 k))

private theorem stdioCloseOffsetsChecked :
    entries.all (fun e => stdioCloseCount e.fn.name == 0 || stdioCloseOffsetsOK e) = true := by
  decide +kernel

private theorem stdioCloseBlocksOfChecked {f : Sym} {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, stdioCloseCount f ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin (stdioCloseCount f),
      (e₀.func.blocks i.val).any (ClosureCertificate.targets stdioCloseCount f) = true) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets stdioCloseCount f body = true := by
  intro e found b body hb
  cases Option.some.inj (found.symm.trans lookup)
  have hlt : b < stdioCloseCount f := by
    apply Nat.lt_of_not_ge
    intro hge
    rw [past b hge] at hb
    contradiction
  simpa only [hb, Option.any_some] using checked ⟨b, hlt⟩

local macro "check_stdio_close_sym" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact stdioCloseBlocksOfChecked
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place)
    (by decide +kernel))

private theorem stdioCloseBlocks_closed :
    ∀ {f e}, 0 < stdioCloseCount f → image.entry f = some e →
      ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets stdioCloseCount f body = true := by
  intro f e hpos
  have hmem : f ∈ stdioCloseClosureNames := (stdioCloseCount_pos_iff f).mp hpos
  simp only [stdioCloseClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · check_stdio_close_sym "__aio_close" Fn.__aio_close.fn place___aio_close Fn.__aio_close.blocks_past
  · check_stdio_close_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · check_stdio_close_sym "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.blocks_past
  · check_stdio_close_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past

def stdioCloseCert : ClosureCertificate where
  count := stdioCloseCount
  userPC _ pc := MallocReach.ordinaryPC pc = true
  blocks := stdioCloseBlocks_closed
  addresses := by
    intro f e member found i
    obtain ⟨registered, name⟩ := Image.ofList_entry_eq_some found
    have ok := List.all_eq_true.mp stdioCloseOffsetsChecked _ registered
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with zero | yes
    · exfalso; rw [name] at zero; omega
    · exact List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))

noncomputable def stdioCloseClosure : Musl.Stdio.Interior.Closure where
  names := stdioCloseClosureNamesRec
  certificate := stdioCloseCert
  certificateMember := fun f hf => (stdioCloseCount_pos_iff f).mpr hf

theorem stdioClose_mem_stdioCloseClosure :
    "__stdio_close" ∈ stdioCloseClosure.names.names := by decide +kernel

theorem stdioCloseClosure_noEp :
    ∀ f b fpOff fpDelta, ¬ stdioCloseClosure.names.isEpilogue f b fpOff fpDelta :=
  fun _ _ _ _ h => h

theorem stdioCloseClosure_excludesHeap : ExcludesHeapEntries stdioCloseClosure := by
  intro _ pc hpc
  change MallocReach.ordinaryPC pc = true at hpc
  simp only [MallocReach.ordinaryPC, Bool.and_eq_true, bne_iff_ne] at hpc
  exact ⟨hpc.1.1.1, hpc.1.1.2, hpc.1.2⟩

theorem stdioCloseClosure_sites {l entry start stack now x}
    (w : Walked stdioCloseClosure l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    SiteFacts l now := by
  apply MallocReach.ordinarySites
  cases w.location inside with
  | user run _ => exact (w.interiorPC inside).2 run
  | pending _ _ _ kpc =>
    have ripEq : (atPrefix l now).RIP = Machine.syscallEntry :=
      (congrArg (fun s : KernelState => s.RIP) inside.physical.2).trans kpc
    rw [ripEq]
    exact MallocReach.kernelEntryOrdinary

/-! ### 2. `Main.BuildTokenizerSampler.ClosureWrites` and `Observed` for `stdioCloseClosure` -/

section StdioCloseWritesAndDecode
open WriteForms WriteCheck

certify_file_blocks __stdio_close 5 as wfStdioClose

private theorem wfAioCloseB0 (π : Placement) : BodyKeeps (Fn.__aio_close.b0 π) := by
  unfold Fn.__aio_close.b0
  check_file_body LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.b0

private theorem wfAioClose :
    ∀ b body, (Fn.__aio_close.ir place___aio_close).blocks b = some body → BodyKeeps body :=
  tableNode _ _ _ (wfAioCloseB0 _) tableNil tableNil

theorem stdioCloseWrites : Llama2c.Main.BuildTokenizerSampler.ClosureWrites stdioCloseCert := by
  intro f e member lookup
  have hmem : f ∈ stdioCloseClosureNames := (stdioCloseCount_pos_iff f).mp member
  simp only [stdioCloseClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · registered_write lookup "__aio_close" Fn.__aio_close.fn place___aio_close wfAioClose
  · exact sharedWrites (by decide) lookup
  · registered_write lookup "__stdio_close" Fn.__stdio_close.fn place___stdio_close wfStdioClose
  · exact sharedWrites (by decide) lookup

private def entryAllOrdinary (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun off => Observe.requirement (e.place.base + BitVec.ofNat 64 off) == .ordinary)

private theorem entryAllOrdinary_at {e : Entry KernelData} (h : entryAllOrdinary e = true) (i : Nat) :
    Observe.requirement (e.place.pc e.fn.code i) = .ordinary :=
  beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets i)))

private theorem decodeStdioClose : Observe.table ⟨Fn.__stdio_close.fn, place___stdio_close⟩ = true := by
  check_decodes

private theorem decodeAioClose : Observe.table ⟨Fn.__aio_close.fn, place___aio_close⟩ = true := by
  check_decodes

private theorem stdioCloseSymbolCheck {f : Sym} {e : Entry KernelData}
    (mem : stdioCloseMember f) (found : image.entry f = some e) :
    Observe.table e = true ∧ ∀ i, Observe.requirement (e.place.pc e.fn.code i) = .ordinary := by
  simp only [stdioCloseMember, stdioCloseClosureNames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · have lk : image.entry "__aio_close" = some ⟨Fn.__aio_close.fn, place___aio_close⟩ := rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ⟨decodeAioClose, entryAllOrdinary_at (by decide +kernel)⟩
  · have lk : image.entry "__errno_location" = some ⟨Fn.__errno_location.fn, place___errno_location⟩ := rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ⟨Observe.decodeErrnoLocation, entryAllOrdinary_at (by decide +kernel)⟩
  · have lk : image.entry "__stdio_close" = some ⟨Fn.__stdio_close.fn, place___stdio_close⟩ := rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ⟨decodeStdioClose, entryAllOrdinary_at (by decide +kernel)⟩
  · have lk : image.entry "__syscall_ret" = some ⟨Fn.__syscall_ret.fn, place___syscall_ret⟩ := rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ⟨Observe.decodeSyscallRet, entryAllOrdinary_at (by decide +kernel)⟩

/-- Every accepted user instruction inside a `ScratchDepth.Interior.Walked stdioCloseClosure` satisfies
    the observation rule (`Observed`). -/
theorem stdioCloseObserved {l entry start stack now x y input events}
    (w : Walked stdioCloseClosure l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y events) :
    Observed l x.machine (.run input) := by
  obtain ⟨mayFault, i, tid, outer, sp, states⟩ := w
  cases st : (states inside).1.1 with
  | @user source actual _ _ ag run _ _ _ _ active _ =>
    have rel := (running_relation ag run).boundary
    obtain ⟨e, found, rip⟩ := rel.rip
    let j := e.fn.code.firsts.get actual.label + actual.index
    change x.machine.RIP = e.place.pc e.fn.code j at rip
    obtain ⟨dec, ord⟩ := stdioCloseSymbolCheck active.member found
    have valid : Observe.checkedPC x.machine.RIP = true :=
      rip ▸ List.all_eq_true.mp dec _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j))
    obtain ⟨lo, hi⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q hq
    simp only [Composition.decodeAt, List.mem_singleton] at hq
    subst q
    exact Observe.decoded rfl (Observe.fetch ag run lo hi) valid (by rw [rip, ord]; trivial)
  | pending _ _ call _ _ _ _ _ =>
    rcases call.pending.any (K := instrs.knows) call.agrees (.run input) with
      reject | ⟨bad, _⟩ | ⟨_, bad⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
      first | contradiction | (rw [go] at reject; contradiction)

end StdioCloseWritesAndDecode

/-! ### 3. Exact 35 straight-line `fclose` helper blocks -/

/-- The exact 35 `(fn, block)` pairs executed across the four straight-line
    `fclose` segments (`b0..b2` + empty `fflush`; `b3..b20` + list lock/unlink;
    `free(NULL)` + `b21`; `b22..b5`). Every one has zero LOCK/HLT instructions. -/
def FcloseStraightBlock (f : Sym) (b : Nat) : Bool :=
  match f with
  | "fclose" => ([0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List Nat).contains b
  | "fflush" => ([0, 1, 2, 5, 7, 8, 9] : List Nat).contains b
  | "__unlist_locked_file" => b == 0
  | "__ofl_lock" => b == 0 || b == 1
  | "__ofl_unlock" => b == 0
  | "__lock" => b == 0 || b == 3
  | "__unlock" => b == 0 || b == 1
  | "free" => b == 0
  | "__libc_free" => b == 0 || b == 38
  | _ => false

/-- The 34 straight-line `fclose` blocks that never touch a public heap/exit PC. -/
def FcloseNonFreeBlock (f : Sym) (b : Nat) : Bool :=
  f != "free" && FcloseStraightBlock f b

theorem FcloseNonFreeBlock.straight {f b} (h : FcloseNonFreeBlock f b = true) :
    FcloseStraightBlock f b = true :=
  (Bool.and_eq_true_iff.mp h).2

private theorem straightMemberFile {f b} (h : FcloseStraightBlock f b = true) :
    f ∈ fileClosureNames := by
  unfold FcloseStraightBlock at h
  split at h <;> first | contradiction | decide +kernel

/-- Expiry-locality at any instruction boundary inside a straight-line `fclose`
    block, read directly off `Certificates.FileReader.Registered.fileRegistered_all`. -/
theorem straightLocalAt {root t s} (pos : ThreadAt instrs root t s)
    (h : FcloseStraightBlock t.fn t.label = true) :
    ExpiryLocal code t.cursor.body := by
  obtain ⟨e, found, ⟨body, block⟩, is, _, place, bodyEq, _⟩ := pos
  have whole := (fileRegistered_all t.fn (straightMemberFile h)).locality e found t.label trivial body block
  rw [← ((instrs.fn _ _ found).block _ _ block).block] at whole
  have rest := residual_local whole t.index
  rw [place] at rest
  exact bodyEq.symm ▸ rest

section StraightWrites
open WriteForms WriteCheck

private theorem opKeepsCallMemFclose {p am rs} :
    OpKeeps (.exec p (ForAllInputs (DataCallMemPre p am))
      (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) rs) := by
  intro args m v k ev start files
  rw [exec_callMem_kernel_ptr] at ev
  split at ev <;> cases ev
  rename_i h
  exact files.store h.1.1

local elab "check_fclose_write" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainTarget
  let op := goal.getAppArgs.back!
  if op.isAppOf ``OpOn.exec then
    let args := op.getAppArgs
    let pre := args[args.size - 3]!
    if (pre.find? (·.isConstOf ``DataCallMemPre)).isSome then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact opKeepsCallMemFclose))
      return
  Lean.Elab.Tactic.evalTactic (← `(tactic| check_file_write))

local macro "check_fclose_body" body:ident : tactic => `(tactic|
  (unfold $body
   simp only [cutBlock, Llama2c.Main.BuildTokenizerSampler.BodyKeeps, and_true]
   repeat' apply And.intro
   all_goals first | exact True.intro | check_fclose_write))

local elab "certify_fclose_blocks " symbol:ident count:num " as " result:ident : command => do
  let name := symbol.getId
  let path := `ProvableZdr.Llama2c.Img.Fn ++ name
  let ir := Lean.mkIdent (path ++ `ir)
  let place := Lean.mkIdent (`ProvableZdr.Llama2c.Img ++ Lean.Name.mkSimple ("place_" ++ name.toString))
  let theoremName := fun (i : Nat) => Lean.mkIdent <| result.getId.appendAfter ("_b" ++ toString i)
  for i in [:count.getNat] do
    let b := Lean.mkIdent (path ++ Lean.Name.mkSimple ("b" ++ toString i))
    let h := theoremName i
    Lean.Elab.Command.elabCommand (← `(private theorem $h (π : Placement) : Llama2c.Main.BuildTokenizerSampler.BodyKeeps ($b π) := by check_fclose_body $b))
  let rec tree (fuel index stride : Nat) : Lean.Elab.Command.CommandElabM Lean.Term := do
    if index ≥ count.getNat then return ← `(tableNil)
    match fuel with
    | 0 => throwError "inconsistent block count"
    | n + 1 =>
      let h := theoremName index
      let left ← tree n (index + stride) (2 * stride)
      let right ← tree n (index + 2 * stride) (2 * stride)
      `(tableNode _ _ _ ($h $place) $left $right)
  let proof ← tree (count.getNat + 1) 0 1
  Lean.Elab.Command.elabCommand (← `(private theorem $result : ∀ b body, ($ir $place).blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body :=
    $proof))

certify_fclose_blocks fclose 24 as wfFclose
certify_file_blocks __unlist_locked_file 1 as wfUnlist
certify_file_blocks __ofl_lock 2 as wfOflLock
certify_file_blocks __ofl_unlock 1 as wfOflUnlock

private theorem wfFflush0 : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Fn.fflush.b0 place_fflush) := by check_fclose_body Fn.fflush.b0
private theorem wfFflush1 : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Fn.fflush.b1 place_fflush) := by check_fclose_body Fn.fflush.b1
private theorem wfFflush2 : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Fn.fflush.b2 place_fflush) := by check_fclose_body Fn.fflush.b2
private theorem wfFflush5 : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Fn.fflush.b5 place_fflush) := by check_fclose_body Fn.fflush.b5
private theorem wfFflush7 : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Fn.fflush.b7 place_fflush) := by check_fclose_body Fn.fflush.b7
private theorem wfFflush8 : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Fn.fflush.b8 place_fflush) := by check_fclose_body Fn.fflush.b8
private theorem wfFflush9 : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Fn.fflush.b9 place_fflush) := by check_fclose_body Fn.fflush.b9

theorem straightBlockWrites {f b e body} (h : FcloseStraightBlock f b = true)
    (found : image.entry f = some e) (hb : e.func.blocks b = some body) :
    Llama2c.Main.BuildTokenizerSampler.BodyKeeps body := by
  unfold FcloseStraightBlock at h
  split at h
  · have hall : ∀ b body, e.func.blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body := by
      registered_write found "fclose" Fn.fclose.fn place_fclose wfFclose
    exact hall b body hb
  · have lk : image.entry "fflush" = some ⟨Fn.fflush.fn, place_fflush⟩ := rfl
    cases Option.some.inj (lk.symm.trans found)
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change (Fn.fflush.ir place_fflush).blocks _ = some body at hb
      simp only [Fn.fflush.ir, Fn.fflush.blockTable, Table.reduceGet?, Option.some.injEq] at hb
      subst body
    · exact wfFflush0
    · exact wfFflush1
    · exact wfFflush2
    · exact wfFflush5
    · exact wfFflush7
    · exact wfFflush8
    · exact wfFflush9
  · have hall : ∀ b body, e.func.blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body := by
      registered_write found "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file wfUnlist
    exact hall b body hb
  · have hall : ∀ b body, e.func.blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body := by
      registered_write found "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock wfOflLock
    exact hall b body hb
  · have hall : ∀ b body, e.func.blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body := by
      registered_write found "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock wfOflUnlock
    exact hall b body hb
  · exact sharedWrites (by decide) found b body hb
  · exact sharedWrites (by decide) found b body hb
  · have hall : ∀ b body, e.func.blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body := by
      registered_write found "free" Fn.free.fn place_free WriteForms.free
    exact hall b body hb
  · have hall : ∀ b body, e.func.blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body := by
      registered_write found "__libc_free" Fn.__libc_free.fn place___libc_free WriteForms.libcFree
    exact hall b body hb
  · contradiction

private theorem opsTailFclose {n m} (ops : Ops (OpOn KernelData) n m) {tail : Body KernelData m}
    (all_ : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (ops.append tail)) : Llama2c.Main.BuildTokenizerSampler.BodyKeeps tail := by
  induction ops with
  | nil => exact all_
  | letOp _ _ _ ih => exact ih all_.2

private theorem dropBodyFclose {n} (is : InstrsOn KernelData Target Target.sig n)
    (all_ : Llama2c.Main.BuildTokenizerSampler.BodyKeeps is.block) (i : Nat) : Llama2c.Main.BuildTokenizerSampler.BodyKeeps (is.drop i).2.block := by
  induction is generalizing i with
  | last => cases i <;> exact all_
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact all_
    | succ i => exact ih (opsTailFclose _ all_) i

/-- Every straight-line `fclose` cursor preserves file pages (`Main.BuildTokenizerSampler.BodyKeeps`). -/
theorem straightCursor {t base s} (hat : ThreadAt instrs base t s)
    (h : FcloseStraightBlock t.fn t.label = true) :
    Llama2c.Main.BuildTokenizerSampler.BodyKeeps t.cursor.body := by
  obtain ⟨e, found, ⟨whole, block⟩, is, _, pos, bodyEq, _⟩ := hat
  have all_ := straightBlockWrites h found block
  rw [← ((instrs.fn _ _ found).block _ _ block).block] at all_
  have residual := dropBodyFclose _ all_ t.index
  rw [pos] at residual
  exact bodyEq.symm ▸ residual

end StraightWrites

section StraightDecodeAndPC

private def blockIdxOrdinary (e : Entry KernelData) (bs : List Nat) : Bool :=
  bs.all fun b =>
    (List.range (e.func.counts b).length).all fun j =>
      Observe.requirement (e.place.pc e.fn.code (e.fn.code.firsts.get b + j)) == .ordinary

private theorem blockIdxOrdinary_at {e : Entry KernelData} {bs : List Nat}
    (h : blockIdxOrdinary e bs = true) {b j : Nat} (hb : b ∈ bs) (hj : j < (e.func.counts b).length) :
    Observe.requirement (e.place.pc e.fn.code (e.fn.code.firsts.get b + j)) = .ordinary := by
  have h1 := List.all_eq_true.mp h b hb
  exact beq_iff_eq.mp (List.all_eq_true.mp h1 j (List.mem_range.mpr hj))

private theorem decodeFclose : Observe.table ⟨Fn.fclose.fn, place_fclose⟩ = true := by check_decodes
private theorem decodeUnlist : Observe.table ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩ = true := by check_decodes
private theorem decodeOflLock : Observe.table ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ = true := by check_decodes
private theorem decodeOflUnlock : Observe.table ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ = true := by check_decodes

private noncomputable def fflushSelectedChecked : Bool :=
  ([0, 1, 2, 5, 7, 8, 9] : List Nat).all fun b =>
    (List.range ((Fn.fflush.ir place_fflush).counts b).length).all fun j =>
      let pc := place_fflush.pc Fn.fflush.fn.code (Fn.fflush.fn.code.firsts.get b + j)
      Observe.checkedPC pc && (Observe.requirement pc == .ordinary)

private theorem decodeFflushSelected : fflushSelectedChecked = true := by
  delta fflushSelectedChecked Observe.checkedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

private theorem threadIndexLt {root t s e} (hat : ThreadAt instrs root t s)
    (found : image.entry t.fn = some e) :
    t.index < (e.func.counts t.label).length := by
  obtain ⟨e', found', _, is, _, _, _, counts, _⟩ := hat
  cases Option.some.inj (found'.symm.trans found)
  have hlen := congrArg List.length counts
  simp only [List.length_drop] at hlen
  have hpos := List.length_pos_iff.mpr is.counts_ne_nil
  omega

private theorem straightPcChecked {root t s e} (hat : ThreadAt instrs root t s)
    (h : FcloseStraightBlock t.fn t.label = true) (found : image.entry t.fn = some e) :
    let pc := e.place.pc e.fn.code (e.fn.code.firsts.get t.label + t.index)
    Observe.checkedPC pc = true ∧ Observe.requirement pc = .ordinary := by
  have hidx := threadIndexLt hat found
  have ofTable (dec : Observe.table e = true)
      (ord : Observe.requirement (e.place.pc e.fn.code (e.fn.code.firsts.get t.label + t.index)) = .ordinary) :
      Observe.checkedPC (e.place.pc e.fn.code (e.fn.code.firsts.get t.label + t.index)) = true ∧
      Observe.requirement (e.place.pc e.fn.code (e.fn.code.firsts.get t.label + t.index)) = .ordinary :=
    ⟨List.all_eq_true.mp dec _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets _)), ord⟩
  unfold FcloseStraightBlock at h
  split at h
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.fclose.fn, place_fclose⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ofTable decodeFclose (entryAllOrdinary_at (by decide +kernel) _)
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.fflush.fn, place_fflush⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    have hb : t.label ∈ ([0, 1, 2, 5, 7, 8, 9] : List Nat) := by simpa using h
    have h1 := List.all_eq_true.mp decodeFflushSelected t.label hb
    have h2 := List.all_eq_true.mp h1 t.index (List.mem_range.mpr hidx)
    obtain ⟨hc, ho⟩ := Bool.and_eq_true_iff.mp h2
    exact ⟨hc, beq_iff_eq.mp ho⟩
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ofTable decodeUnlist (entryAllOrdinary_at (by decide +kernel) _)
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ofTable decodeOflLock (entryAllOrdinary_at (by decide +kernel) _)
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ofTable decodeOflUnlock (entryAllOrdinary_at (by decide +kernel) _)
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__lock.fn, place___lock⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    have hb : t.label ∈ ([0, 3] : List Nat) := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h0 | h1
      · simp [h0]
      · simp [h1]
    exact ofTable Observe.decodeLock (blockIdxOrdinary_at (bs := [0, 3]) (by decide +kernel) hb hidx)
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__unlock.fn, place___unlock⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    have hb : t.label ∈ ([0, 1] : List Nat) := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h0 | h1
      · simp [h0]
      · simp [h1]
    exact ofTable Observe.decodeUnlock (blockIdxOrdinary_at (bs := [0, 1]) (by decide +kernel) hb hidx)
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.free.fn, place_free⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact ofTable Observe.decodeFree (entryAllOrdinary_at (by decide +kernel) _)
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__libc_free.fn, place___libc_free⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    have hb : t.label ∈ ([0, 38] : List Nat) := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h0 | h1
      · simp [h0]
      · simp [h1]
    exact ofTable Observe.decodeLibcFree (blockIdxOrdinary_at (bs := [0, 38]) (by decide +kernel) hb hidx)
  · contradiction

/-- Every instruction in any of the 35 straight-line `fclose` blocks satisfies
    `Observe.Decoded`. -/
theorem straightDecoded {x : State image} {tid t} (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (h : FcloseStraightBlock t.fn t.label = true) :
    Observe.Decoded x.machine := by
  have rel := (running_relation ag run).boundary
  obtain ⟨e, found, rip⟩ := rel.rip
  obtain ⟨valid, ord⟩ := straightPcChecked rel h found
  have valid' : Observe.checkedPC x.machine.RIP = true := rip ▸ valid
  obtain ⟨lo, hi⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp valid').1
  exact Observe.decoded rfl (Observe.fetch ag run lo hi) valid' (by rw [rip, ord]; trivial)

theorem straightObserved {l x t input} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (h : FcloseStraightBlock t.fn t.label = true) :
    Observed l x.machine (.run input) := by
  refine ⟨by simp [Composition.callAt], ?_⟩
  intro q hq
  simp only [Composition.decodeAt, List.mem_singleton] at hq
  subst q
  exact straightDecoded ag run h

private def entryPcSat (P : BitVec 64 → Bool) (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off => P (e.place.base + BitVec.ofNat 64 off)

private theorem entryPcSat_at {P : BitVec 64 → Bool} {e : Entry KernelData}
    (h : entryPcSat P e = true) (i : Nat) : P (e.place.pc e.fn.code i) = true :=
  List.all_eq_true.mp h _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets i))

private def nonBackSitePC (pc : BitVec 64) : Bool :=
  pc != 0x40639d && pc != 0x406040 && pc != 0x401040 && pc != 0x401220

private def nonFreeNonBackPC (pc : BitVec 64) : Bool :=
  MallocReach.ordinaryPC pc && pc != 0x401220

/-- Every PC in all 35 straight-line `fclose` blocks (including `free` b0 at
    `0x406127`) avoids `malloc`, `calloc`, `exit`, and `.tokenizerBack`. -/
theorem straightPcSafe {x : State image} {tid t} (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (h : FcloseStraightBlock t.fn t.label = true) :
    nonBackSitePC x.machine.RIP = true := by
  obtain ⟨e, found, rip⟩ := (running_relation ag run).boundary.rip
  rw [rip]
  unfold FcloseStraightBlock at h
  split at h
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.fclose.fn, place_fclose⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.fflush.fn, place_fflush⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__lock.fn, place___lock⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__unlock.fn, place___unlock⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.free.fn, place_free⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · rename_i fnEq
    have lk : image.entry t.fn = some ⟨Fn.__libc_free.fn, place___libc_free⟩ := by rw [fnEq]; rfl
    cases Option.some.inj (lk.symm.trans found)
    exact entryPcSat_at (by decide +kernel) _
  · contradiction

/-- Every PC in all 34 non-`free` straight-line `fclose` blocks satisfies
    `MallocReach.ordinaryPC` (avoiding `0x406127` as well) and `≠ 0x401220`. -/
theorem straightNonFreeOrdinary {x : State image} {tid t} (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (h : FcloseNonFreeBlock t.fn t.label = true) :
    MallocReach.ordinaryPC x.machine.RIP = true ∧ x.machine.RIP ≠ 0x401220 := by
  obtain ⟨hne, hst⟩ := Bool.and_eq_true_iff.mp h
  have hneFree : t.fn ≠ "free" := bne_iff_ne.mp hne
  obtain ⟨e, found, rip⟩ := (running_relation ag run).boundary.rip
  have hok : nonFreeNonBackPC x.machine.RIP = true := by
    rw [rip]
    unfold FcloseStraightBlock at hst
    split at hst
    · rename_i fnEq
      have lk : image.entry t.fn = some ⟨Fn.fclose.fn, place_fclose⟩ := by rw [fnEq]; rfl
      cases Option.some.inj (lk.symm.trans found)
      exact entryPcSat_at (by decide +kernel) _
    · rename_i fnEq
      have lk : image.entry t.fn = some ⟨Fn.fflush.fn, place_fflush⟩ := by rw [fnEq]; rfl
      cases Option.some.inj (lk.symm.trans found)
      exact entryPcSat_at (by decide +kernel) _
    · rename_i fnEq
      have lk : image.entry t.fn = some ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩ := by rw [fnEq]; rfl
      cases Option.some.inj (lk.symm.trans found)
      exact entryPcSat_at (by decide +kernel) _
    · rename_i fnEq
      have lk : image.entry t.fn = some ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ := by rw [fnEq]; rfl
      cases Option.some.inj (lk.symm.trans found)
      exact entryPcSat_at (by decide +kernel) _
    · rename_i fnEq
      have lk : image.entry t.fn = some ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ := by rw [fnEq]; rfl
      cases Option.some.inj (lk.symm.trans found)
      exact entryPcSat_at (by decide +kernel) _
    · rename_i fnEq
      have lk : image.entry t.fn = some ⟨Fn.__lock.fn, place___lock⟩ := by rw [fnEq]; rfl
      cases Option.some.inj (lk.symm.trans found)
      exact entryPcSat_at (by decide +kernel) _
    · rename_i fnEq
      have lk : image.entry t.fn = some ⟨Fn.__unlock.fn, place___unlock⟩ := by rw [fnEq]; rfl
      cases Option.some.inj (lk.symm.trans found)
      exact entryPcSat_at (by decide +kernel) _
    · rename_i fnEq; exact (hneFree fnEq).elim
    · rename_i fnEq
      have lk : image.entry t.fn = some ⟨Fn.__libc_free.fn, place___libc_free⟩ := by rw [fnEq]; rfl
      cases Option.some.inj (lk.symm.trans found)
      exact entryPcSat_at (by decide +kernel) _
    · contradiction
  simp only [nonFreeNonBackPC, Bool.and_eq_true, bne_iff_ne] at hok
  exact hok

theorem straightSiteFacts {l now x t} (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (state : atPrefix l now = x.machine) (h : FcloseStraightBlock t.fn t.label = true) :
    SiteFacts l now := by
  have ok := straightPcSafe ag run h
  simp only [nonBackSitePC, Bool.and_eq_true, bne_iff_ne] at ok
  apply siteFactsOfOrdinary
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  change (atPrefix l now).RIP ≠ p
  rw [state]
  rcases hp with rfl | rfl | rfl
  · exact ok.1.1.1
  · exact ok.1.1.2
  · exact ok.1.2

theorem straightNotBack {l x t s₀} (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (h : FcloseStraightBlock t.fn t.label = true) (done_ : RowStop l .tokenizer s₀ x.machine) :
    False := by
  have ok := straightPcSafe ag run h
  simp only [nonBackSitePC, Bool.and_eq_true, bne_iff_ne] at ok
  exact ok.2 done_.1.1.1.rip

theorem straightNonFreeNotPublic {l now x t} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (state : atPrefix l now = x.machine)
    (h : FcloseNonFreeBlock t.fn t.label = true) :
    ¬ publicAt l now := by
  apply MallocReach.noPublic
  rw [state]
  exact (straightNonFreeOrdinary ag run h).1

theorem straightNonFreeRequestNone {l now x t} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (state : atPrefix l now = x.machine)
    (h : FcloseNonFreeBlock t.fn t.label = true) :
    publicRequest (atPrefix l now) (atPrefix l now).RIP = none := by
  have ord := (straightNonFreeOrdinary ag run h).1
  simp only [MallocReach.ordinaryPC, Bool.and_eq_true, bne_iff_ne] at ord
  unfold publicRequest
  rw [state, ite_eq_right ord.1.1.1, ite_eq_right ord.1.1.2, ite_eq_right ord.1.2]

end StraightDecodeAndPC

/-! ### 4. `StepsAll` and timer-aware straight-line `fclose` span (`straightWalk`) -/

/-- Every intermediate thread strictly before the end of a `StepsN` walk
    satisfies `P`. -/
def StepsAll (P : Thread KernelData → Prop) {n : Nat} {a b : Thread KernelData}
    (_walk : StepsN image n a b) : Prop :=
  ∀ j < n, ∀ t, StepsN image j a t → P t

theorem StepsAll.zero {P a} : StepsAll P (StepsN.zero (img := image) a) :=
  fun _ hj _ _ => (Nat.not_lt_zero _ hj).elim

theorem StepsAll.succ {P n} {a mid b : Thread KernelData}
    {step : a.step image = .next mid} {rest : StepsN image n mid b}
    (ha : P a) (hrest : StepsAll P rest) : StepsAll P (StepsN.succ step rest) := by
  intro j hj t hjt
  cases j with
  | zero => cases hjt; exact ha
  | succ j' =>
    cases hjt with
    | succ s' tail =>
      rw [step] at s'
      cases s'
      exact hrest j' (Nat.lt_of_succ_lt_succ hj) t tail

theorem StepsAll.tail {P n} {a mid b : Thread KernelData}
    {step : a.step image = .next mid} {rest : StepsN image n mid b}
    (h : StepsAll P (StepsN.succ step rest)) : StepsAll P rest :=
  fun j hj t hjt => h (j + 1) (Nat.succ_lt_succ hj) t (.succ step hjt)

theorem StepsAll.head {P n} {a mid b : Thread KernelData}
    {step : a.step image = .next mid} {rest : StepsN image n mid b}
    (h : StepsAll P (StepsN.succ step rest)) : P a :=
  h 0 (Nat.zero_lt_succ n) a (.zero a)

theorem StepsAll.mono {P Q n} {a b : Thread KernelData} {walk : StepsN image n a b}
    (imp : ∀ t, P t → Q t) (h : StepsAll P walk) : StepsAll Q walk :=
  fun j hj t hjt => imp t (h j hj t hjt)

theorem StepsAll.trans {P n m} {a b c : Thread KernelData}
    {p : StepsN image n a b} {q : StepsN image m b c}
    (hp : StepsAll P p) (hq : StepsAll P q) : StepsAll P (p.trans q) := by
  intro j hj t hjt
  rcases Nat.lt_or_ge j n with lt | ge
  · exact hp j lt t hjt
  · exact hq (j - n) (by omega) t (Musl.Fmt.Scan.stepsPrefix' p hjt ge)

theorem StepsAll.of_singleBlock {P F n} {a b : Thread KernelData}
    (fn : image.func a.fn = some F) (walk : StepsN image n a b)
    (idx0 : a.index = 0) (hle : n ≤ (F.counts a.label).length)
    (loc : ExpiryLocal code a.cursor.body)
    (hold : ∀ t, t.fn = a.fn → t.label = a.label → t.index < (F.counts a.label).length →
      ExpiryLocal code t.cursor.body → P t) :
    StepsAll P walk := by
  intro j hj t hjt
  have inner := localInsideBlock hjt fn (by rw [idx0, Nat.zero_add]; omega) loc
  exact hold t inner.1 inner.2.1 (by rw [inner.2.2.1, idx0, Nat.zero_add]; omega) inner.2.2.2

theorem StepsAll.of_blockStep {P F} {a b : Thread KernelData}
    (fn : image.func a.fn = some F) (go : a.blockStep image = .next b)
    (idx0 : a.index = 0) (pos : 0 < (F.counts a.label).length)
    (loc : ExpiryLocal code a.cursor.body)
    (hold : ∀ t, t.fn = a.fn → t.label = a.label → t.index < (F.counts a.label).length →
      ExpiryLocal code t.cursor.body → P t) :
    StepsAll P (StepsN.of_blockStep fn go) :=
  StepsAll.of_singleBlock fn (StepsN.of_blockStep fn go) idx0 (by rw [idx0, Nat.sub_zero]; omega) loc hold

theorem StepsAll.expired {P : Thread KernelData → Prop} {n} {a b : Thread KernelData}
    {walk : StepsN image n a b}
    (h : StepsAll P walk)
    (loc : ∀ {j v}, StepsN image j a v → j < n → ExpiryLocal code v.cursor.body)
    (stable : ∀ t m, P t → P (t.withStore m))
    (f : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    StepsAll P (expiredPath walk loc f st dl tm) := by
  induction walk with
  | zero => exact StepsAll.zero
  | @succ m u mid v step rest ih =>
    have s' := stepExpiredOfLocal (loc (.zero _) (Nat.zero_lt_succ m)) step f st dl tm
    have r' := expiredPath rest (fun pre short => loc (.succ step pre) (Nat.succ_lt_succ short)) f st dl tm
    exact StepsAll.succ (step := s') (rest := r')
      (stable u _ (StepsAll.head (step := step) (rest := rest) h))
      (ih (StepsAll.tail (step := step) (rest := rest) h)
        (fun pre short => loc (.succ step pre) (Nat.succ_lt_succ short)))

/-- Per-step invariant carried along a straight-line non-`free` `fclose` walk. -/
def StraightStep (target : BitVec 64) (t : Thread KernelData) : Prop :=
  FcloseNonFreeBlock t.fn t.label = true ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some target

theorem StraightStep.withStore {target t m} (h : StraightStep target t) :
    StraightStep target (t.withStore m) := h

private def nonFreeTargetPC (pc : BitVec 64) : Bool :=
  pc != 0x40ef09 && pc != 0x406127 && pc != 0x4044db

/-- Every instruction PC of every non-`free` straight-line `fclose` block
    avoids the three straight-walk boundary targets (`__stdio_close` `0x40ef09`,
    `free` `0x406127`, and `build_tokenizer` block 21 `0x4044db`). -/
theorem straightNonFreeNeTarget {t : Thread KernelData} {target : BitVec 64}
    (h : FcloseNonFreeBlock t.fn t.label = true)
    (ht : target = 0x40ef09 ∨ target = 0x406127 ∨ target = 0x4044db) :
    Thread.pc image t ≠ some target := by
  obtain ⟨hne, hst⟩ := Bool.and_eq_true_iff.mp h
  have hneFree : t.fn ≠ "free" := bne_iff_ne.mp hne
  change (image.entry t.fn).map _ ≠ some target
  have checkEntry : ∀ e : Entry KernelData, image.entry t.fn = some e →
      entryPcSat nonFreeTargetPC e = true →
      (image.entry t.fn).map (fun e => e.place.pc e.fn.code (e.fn.code.firsts.get t.label + t.index)) ≠
        some target := by
    intro e found ok eq
    rw [found, Option.map_some] at eq
    have heq := Option.some.inj eq
    have hsat := entryPcSat_at ok (e.fn.code.firsts.get t.label + t.index)
    rw [heq] at hsat
    simp only [nonFreeTargetPC, Bool.and_eq_true, bne_iff_ne] at hsat
    rcases ht with rfl | rfl | rfl
    · exact hsat.1.1 rfl
    · exact hsat.1.2 rfl
    · exact hsat.2 rfl
  unfold FcloseStraightBlock at hst
  split at hst
  · rename_i fnEq; exact checkEntry ⟨Fn.fclose.fn, place_fclose⟩ (by rw [fnEq]; rfl) (by decide +kernel)
  · rename_i fnEq; exact checkEntry ⟨Fn.fflush.fn, place_fflush⟩ (by rw [fnEq]; rfl) (by decide +kernel)
  · rename_i fnEq; exact checkEntry ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩ (by rw [fnEq]; rfl) (by decide +kernel)
  · rename_i fnEq; exact checkEntry ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩ (by rw [fnEq]; rfl) (by decide +kernel)
  · rename_i fnEq; exact checkEntry ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩ (by rw [fnEq]; rfl) (by decide +kernel)
  · rename_i fnEq; exact checkEntry ⟨Fn.__lock.fn, place___lock⟩ (by rw [fnEq]; rfl) (by decide +kernel)
  · rename_i fnEq; exact checkEntry ⟨Fn.__unlock.fn, place___unlock⟩ (by rw [fnEq]; rfl) (by decide +kernel)
  · rename_i fnEq; exact (hneFree fnEq).elim
  · rename_i fnEq; exact checkEntry ⟨Fn.__libc_free.fn, place___libc_free⟩ (by rw [fnEq]; rfl) (by decide +kernel)
  · contradiction

/-- Every instruction PC of `__libc_free` avoids `fclose` block 21 (`0x4084cd`). -/
theorem libcFreeNeGetlnRet {t : Thread KernelData} (fn : t.fn = "__libc_free") :
    Thread.pc image t ≠ some 0x4084cd := by
  change (image.entry t.fn).map _ ≠ some 0x4084cd
  have lk : image.entry t.fn = some ⟨Fn.__libc_free.fn, place___libc_free⟩ := by rw [fn]; rfl
  rw [lk, Option.map_some]
  intro eq
  have heq := Option.some.inj eq
  have hsat := entryPcSat_at (P := fun pc => pc != 0x4084cd) (e := ⟨Fn.__libc_free.fn, place___libc_free⟩)
    (by decide +kernel) (Fn.__libc_free.fn.code.firsts.get t.label + t.index)
  rw [heq] at hsat
  exact (bne_iff_ne.mp hsat) rfl

/-- Expiry-locality of any block entry in `FcloseStraightBlock`, read directly
    from `Certificates.FileReader.Registered.fileRegistered_all`. -/
theorem straightEntryLocal {f : Sym} {b : Nat} {e : Entry KernelData} {body : Body KernelData}
    (h : FcloseStraightBlock f b = true) (found : image.entry f = some e)
    (hb : e.func.blocks b = some body) :
    ExpiryLocal code body :=
  (fileRegistered_all f (straightMemberFile h)).locality e found b trivial body hb

/-- One-line `StepsAll (StraightStep target)` for any single-block `StepsN` walk
    inside `FcloseNonFreeBlock` targeting `0x40ef09`, `0x406127`, or `0x4044db`. -/
theorem straightSingleBlock {F n target} {a b : Thread KernelData}
    (fn : image.func a.fn = some F) (walk : StepsN image n a b)
    (idx0 : a.index = 0) (hle : n ≤ (F.counts a.label).length)
    (hnf : FcloseNonFreeBlock a.fn a.label = true)
    (loc : ExpiryLocal code a.cursor.body)
    (ht : target = 0x40ef09 ∨ target = 0x406127 ∨ target = 0x4044db) :
    StepsAll (StraightStep target) walk :=
  StepsAll.of_singleBlock fn walk idx0 hle loc fun t hfn hlab _ hloc =>
    ⟨by rw [hfn, hlab]; exact hnf, hloc, straightNonFreeNeTarget (by rw [hfn, hlab]; exact hnf) ht⟩

/-- One-line `StepsAll (StraightStep target)` for any `blockStep = .next` inside
    `FcloseNonFreeBlock` targeting `0x40ef09`, `0x406127`, or `0x4044db`. -/
theorem straightBlockStep {F target} {a b : Thread KernelData}
    (fn : image.func a.fn = some F) (go : a.blockStep image = .next b)
    (idx0 : a.index = 0) (pos : 0 < (F.counts a.label).length)
    (hnf : FcloseNonFreeBlock a.fn a.label = true)
    (loc : ExpiryLocal code a.cursor.body)
    (ht : target = 0x40ef09 ∨ target = 0x406127 ∨ target = 0x4044db) :
    StepsAll (StraightStep target) (StepsN.of_blockStep fn go) :=
  straightSingleBlock fn (StepsN.of_blockStep fn go) idx0 (by rw [idx0, Nat.sub_zero]; omega) hnf loc ht

/-- Position along a straight-line `fclose` walk through `FcloseNonFreeBlock`,
    ending at `endTh` (up to timer expiries on its store). -/
def StraightPos (l : Launch) (start : List Decision) (endTh : Thread KernelData)
    (target : BitVec 64) (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧
  atPrefix l now = y.machine ∧
  Calls.AllocatorReplies.PhysicalFacts l y.machine ∧
  KernelFacts l y.machine ∧
  ∃ u rem v, ∃ walk : StepsN image rem u v,
    StepsAll (StraightStep target) walk ∧
    TimersExpired endTh.cursor.store v.cursor.store ∧
    v = endTh.withStore v.cursor.store ∧
    AtThread l.tid y u ∧ OnlyTask y.machine l.tid

private theorem straightPos_step_all {u rem v target}
    {walk : StepsN image rem u v}
    (all : StepsAll (StraightStep target) walk)
    (pcEnd : Thread.pc image v = some target)
    (away : Thread.pc image u ≠ some target) :
    ∃ rem' mid, ∃ _ : u.step image = .next mid, ∃ rest : StepsN image rem' mid v,
      rem = rem' + 1 ∧
      FcloseNonFreeBlock u.fn u.label = true ∧
      StepsAll (StraightStep target) rest := by
  cases walk with
  | zero => exact (away pcEnd).elim
  | @succ rem' _ mid _ step rest =>
    exact ⟨rem', mid, step, rest, rfl,
      (StepsAll.head (step := step) (rest := rest) all).1,
      StepsAll.tail (step := step) (rest := rest) all⟩

private theorem stepsN_openFiles {n} {u v : Thread KernelData} (walk : StepsN image n u v) :
    v.cursor.store.openFiles = u.cursor.store.openFiles := by
  induction walk with
  | zero => rfl
  | succ step _ ih =>
    have h := congrArg KernelData.openFiles (thread_step_store step)
    exact ih.trans h

private theorem thread_withStore_self (t : Thread KernelData) :
    t = t.withStore t.cursor.store := by
  cases t with
  | mk fn label index cursor stack =>
    cases cursor
    rfl

/-- Timer-aware `LocalExpiry.Span` for any straight-line `fclose` walk through
    `FcloseNonFreeBlock`. -/
noncomputable def straightSpan {l entry endTh target} (start : List Decision)
    (pcEnd : Thread.pc image endTh = some target) (neBack : target ≠ 0x401220) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) target where
  holds := StraightPos l start endTh target
  physical h := h.2.1
  safe h _ _ := h.2.2.1.safe
  network h _ _ id event := engine_network_absent id event (h.2.2.2.1.socketAbsent id)
  zombies h _ _ := by
    obtain ⟨_, _, one, _, _⟩ := h.2.2.2.1.staged
    exact one.zombies
  sites h _ run away := by
    obtain ⟨_, state, _, _, u, rem, v, walk, all, _, hv, active, _⟩ := h
    have same := runningUnique run active.running
    subst same
    have hpcV : Thread.pc image v = some target := by rw [hv]; exact pcEnd
    obtain ⟨_, _, _, _, _, hnf, _⟩ := straightPos_step_all all hpcV away
    exact straightSiteFacts active.agrees active.running state (FcloseNonFreeBlock.straight hnf)
  boundary := by
    intro now y h done_
    obtain ⟨_, _, _, _, u, rem, v, walk, all, _, hv, active, _⟩ := h
    have hpcV : Thread.pc image v = some target := by rw [hv]; exact pcEnd
    cases walk with
    | zero =>
      have rip1 : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
      have rip2 : (Machine.ThreadContext.capture y.machine).RIP = target :=
        ripOfPc active.agrees active.running hpcV
      exact (neBack (rip2.symm.trans rip1)).elim
    | @succ _ _ _ _ step rest =>
      exact (straightNotBack active.agrees active.running
        (FcloseNonFreeBlock.straight (StepsAll.head (step := step) (rest := rest) all).1) done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨⟨p, rfl, outside⟩, state, phys, kern, u', rem, v, walk, all, timesEnd, hv, active, only⟩ := h
    have same := runningUnique run active.running
    subst same
    have hpcV : Thread.pc image v = some target := by rw [hv]; exact pcEnd
    obtain ⟨rem', mid, step, rest, rfl, hnf, allRest⟩ := straightPos_step_all all hpcV away
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := straightNonFreeRequestNone active.agrees active.running state hnf
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) away'
    have forms := straightCursor active.relation.boundary (FcloseNonFreeBlock.straight hnf)
    have phys' := phys.instruction forms active.agrees active.running after_.agrees after_.running step
    have storeEq := thread_step_store step
    have pagesEq := threadNextPage step
    rw [active.relation.store, after_.relation.store] at storeEq pagesEq
    have kern' := Llama2c.Main.BuildTokenizerSampler.kernelOnMain kern storeEq pagesEq
    exact ⟨⟨p ++ [.run i], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      phys', kern', mid, rem', v, rest, allRest, timesEnd, hv, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨⟨p, rfl, outside⟩, state, phys, kern, u', rem, v, walk, all, timesEnd, hv, active, only⟩ := h
    have same := runningUnique run active.running
    subst same
    have hpcV : Thread.pc image v = some target := by rw [hv]; exact pcEnd
    obtain ⟨_, _, _, _, _, hnf, _⟩ := straightPos_step_all all hpcV away
    have away' := straightNonFreeRequestNone active.agrees active.running state hnf
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) away'
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      phys, kern, u, rem, v, walk, all, timesEnd, hv, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨⟨p, rfl, outside⟩, state, phys, kern, u', rem, v, walk, all, timesEnd, hv, active, only⟩ := h
    have same := runningUnique run active.running
    subst same
    have hpcV : Thread.pc image v = some target := by rw [hv]; exact pcEnd
    obtain ⟨_, _, _, _, _, hnf, _⟩ := straightPos_step_all all hpcV away
    have away' := straightNonFreeRequestNone active.agrees active.running state hnf
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) away'
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go; cases go
    have locAll : ∀ {j w}, StepsN image j u w → j < rem → ExpiryLocal code w.cursor.body :=
      fun hjw hlt => (all _ hlt _ hjw).2.1
    have walk' := expiredPath walk locAll fl st dl tm
    have all' := StepsAll.expired all locAll (fun _ _ hp => hp.withStore) fl st dl tm
    have runs : Running (expiredState y fl st dl tm) l.tid
        (u.withStore (expiredKernel u.cursor.store fl st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    have vOpen : v.cursor.store.openFiles = y.machine.external.openFiles :=
      (stepsN_openFiles walk).trans (congrArg KernelData.openFiles active.relation.store)
    have timesEnd' : TimersExpired endTh.cursor.store (expiredKernel v.cursor.store fl st dl tm) :=
      timesEnd.appendExpiry tm (vOpen ▸ found) kind armed
    have hv' : v.withStore (expiredKernel v.cursor.store fl st dl tm) =
        endTh.withStore (expiredKernel v.cursor.store fl st dl tm) := by
      rw [hv]; rfl
    let e : Expiration := ⟨fl, st, dl, tm⟩
    have arm : e.armed y.machine.external := ⟨opened, found, kind, armed⟩
    have phys' : Calls.AllocatorReplies.PhysicalFacts l (expiredState y fl st dl tm).machine :=
      ⟨e.safe phys.safe arm, pipeFrameAfterExpiry dl tm phys.pipe found kind,
       ⟨phys.space.regions, phys.space.ordered,
        ⟨phys.space.allocated.files, phys.space.allocated.mapped⟩⟩, phys.apart⟩
    have kern' : KernelFacts l (expiredState y fl st dl tm).machine :=
      e.kernel kern phys.safe arm
    exact ⟨⟨p ++ [.trigger fl a], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      phys', kern', _, rem, _, walk', all', timesEnd', hv',
      ⟨active.agrees.expired fl st dl tm, runs⟩, onlyTask_expiredKernel only fl st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨_, _, _, _, u', rem, v, walk, all, _, hv, active, _⟩ := h
    have same := runningUnique run active.running
    subst same
    have hpcV : Thread.pc image v = some target := by rw [hv]; exact pcEnd
    obtain ⟨_, _, _, _, _, hnf, _⟩ := straightPos_step_all all hpcV away
    exact straightObserved active.agrees active.running (FcloseNonFreeBlock.straight hnf)

/-- What `straightWalk` delivers at `target`: `OutsidePrefix`, `TimersExpired`
    from `endTh.cursor.store`, `PhysicalFacts`, `KernelFacts`, `WalkReceipts.gap`,
    and exact `th = endTh.withStore y.machine.external`. -/
theorem StraightPos.atTarget {l start endTh target now y th}
    (h : StraightPos l start endTh target now y)
    (run : Running y l.tid th) (pc : Thread.pc image th = some target) :
    ∃ p, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      Calls.AllocatorReplies.PhysicalFacts l y.machine ∧ KernelFacts l y.machine ∧
      TimersExpired endTh.cursor.store y.machine.external ∧
      th = endTh.withStore y.machine.external ∧
      WalkReceipts l now start now := by
  obtain ⟨⟨p, rfl, outside⟩, state, phys, kern, u, rem, v, walk, all, timesEnd, hv, active, _⟩ := h
  have same := runningUnique run active.running
  subst same
  cases walk with
  | zero =>
    have ext : y.machine.external = th.cursor.store := active.relation.store.symm
    have hth : th = endTh.withStore y.machine.external := by rw [ext]; exact hv
    have hwr : WalkReceipts l (start ++ p) start (start ++ p) :=
      .gap (List.prefix_append _ _) outside.noEntry
    exact ⟨p, rfl, outside, state, phys, kern, ext ▸ timesEnd, hth, hwr⟩
  | @succ _ _ _ _ step rest =>
    exact ((StepsAll.head (step := step) (rest := rest) all).2.2 pc).elim

/-- Run any straight-line `StepsN` walk through `FcloseNonFreeBlock` to `endTh`
    (`target ≠ 0x401220`), handing `StraightPos` to the caller's continuation. -/
theorem straightWalk {l entry start x n startTh endTh target b}
    (walk : StepsN image n startTh endTh)
    (all : StepsAll (StraightStep target) walk)
    (pcEnd : Thread.pc image endTh = some target)
    (neBack : target ≠ 0x401220)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted)
    (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid startTh)
    (only : OnlyTask x.machine l.tid)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (next : ∀ {now y th}, StraightPos l start endTh target now y →
      Agrees instrs.lifting y → Running y l.tid th → OnlyTask y.machine l.tid →
      Thread.pc image th = some target →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (n + armedCount x.machine.external)) := by
  have held : StraightPos l start endTh target start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, phys, kern,
      startTh, n, endTh, walk, all, .refl _, thread_withStore_self endTh, ⟨ag, run⟩, only⟩
  have w := Walk.ofSteps walk (fun pre short => (all _ short _ pre).2.1)
  exact (straightSpan start pcEnd neBack).indexedThen next _ ⟨_, _, held, ag, run, only, w, pcEnd⟩ (Nat.le_refl _)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
