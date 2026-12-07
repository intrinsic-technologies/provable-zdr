import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.Core
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms
import ProvableZdr.Llama2c.Main.Exit.EndObserved
import ProvableZdr.Llama2c.ChatLoop.ChatSyscallReplies
import ProvableZdr.Llama2c.Main.Startup.InstructionHalt

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs
open Mallocng.ScratchDepth.Interior Observe
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

inductive ChatReq where
  | ordinary
  | halt
  | ripLock (addr : BitVec 64)
  | locked (base offset : Nat)
  deriving DecidableEq

/-- The 13 register-based locked RMW sites in `chatNames ++ allocatorNames`:
    9 in the allocator (`__libc_free`, `__lock`, `__unlock`, `nontrivial_free`, `alloc_slot`)
    and 4 in stdio locking (`__lockfile`, `__unlockfile`). -/
def isBaseLock (pc : BitVec 64) : Bool :=
  match pc.toNat with
  | 0x406542 | 0x406916
  | 0x40c5a2 | 0x40c5ca | 0x40c5ef | 0x40c610 | 0x40c64f
  | 0x406797 | 0x406dc7
  | 0x40ede1 | 0x40ee63 | 0x40ee09 | 0x40ee14 => true
  | _ => false

/-- Per-PC classification across `chatNames ++ allocatorNames` (excluding `_fini`). -/
noncomputable def chatReq (pc : BitVec 64) : ChatReq :=
  match pc.toNat with
  | 0x406542 | 0x406916 => .locked 3 28
  | 0x40c5a2 | 0x40c5ca | 0x40c5ef | 0x40c610 | 0x40c64f => .locked 7 0
  | 0x406797 | 0x406dc7 => .locked 9 0
  | 0x40ede1 | 0x40ee63 => .locked 2 0x8c
  | 0x40ee09 | 0x40ee14 => .locked 7 0
  | 0x401051 => .ripLock 0x417328
  | 0x408e39 => .ripLock 0x4172ac
  | 0x408e71 => .ripLock 0x4172ac
  | _ => if load1Section.bytes.getD (pc.toNat - 0x401000) == 0xF4 then .halt else .ordinary

noncomputable def chatCheckedPC (pc : BitVec 64) : Bool :=
  decide (0x401000 ≤ pc.toNat ∧ pc.toNat + 15 ≤ 0x401000 + 69718) &&
    (chatReq pc != .ordinary || clean (X86.Decode.selectForm features64 (window pc)))

noncomputable def chatTable (e : Entry KernelData) : Bool :=
  (0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    chatCheckedPC (e.place.base + BitVec.ofNat 64 off)

def noBaseLockTable (e : Entry KernelData) : Bool :=
  (0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    !isBaseLock (e.place.base + BitVec.ofNat 64 off)

noncomputable def chatTableSlice (e : Entry KernelData) (start len : Nat) : Bool :=
  (((0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).drop start).take len).all fun off =>
    chatCheckedPC (e.place.base + BitVec.ofNat 64 off)

noncomputable def chatTableTail (e : Entry KernelData) (start : Nat) : Bool :=
  ((0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).drop start).all fun off =>
    chatCheckedPC (e.place.base + BitVec.ofNat 64 off)

theorem chatTable_of_2 {e : Entry KernelData} {k : Nat}
    (h1 : chatTableSlice e 0 k = true)
    (h2 : chatTableTail e k = true) :
    chatTable e = true := by
  unfold chatTable chatTableSlice chatTableTail at *
  rw [List.drop_zero] at h1
  rw [← List.take_append_drop k (0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets),
      List.all_append, h1, h2]
  rfl

theorem chatTable_of_3 {e : Entry KernelData} {k1 k2 : Nat}
    (h1 : chatTableSlice e 0 k1 = true)
    (h2 : chatTableSlice e k1 k2 = true)
    (h3 : chatTableTail e (k1 + k2) = true) :
    chatTable e = true := by
  apply chatTable_of_2 (k := k1) h1
  unfold chatTableTail chatTableSlice at *
  rw [← List.take_append_drop k2 ((0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).drop k1),
      List.all_append, h2, List.drop_drop, h3]
  rfl

theorem chatTable_of_4 {e : Entry KernelData} {k1 k2 k3 : Nat}
    (h1 : chatTableSlice e 0 k1 = true)
    (h2 : chatTableSlice e k1 k2 = true)
    (h3 : chatTableSlice e (k1 + k2) k3 = true)
    (h4 : chatTableTail e (k1 + k2 + k3) = true) :
    chatTable e = true := by
  apply chatTable_of_3 (k1 := k1) (k2 := k2) h1 h2
  unfold chatTableTail chatTableSlice at *
  rw [← List.take_append_drop k3 ((0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).drop (k1 + k2)),
      List.all_append, h3, List.drop_drop, h4]
  rfl

macro "check_chat_decodes" : tactic => `(tactic|
  (delta chatTable chatCheckedPC chatReq X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [← Array.findSome?_toList]
   decide +kernel))

macro "check_chat_slice" : tactic => `(tactic|
  (delta chatTableSlice chatCheckedPC chatReq X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [← Array.findSome?_toList]
   decide +kernel))

macro "check_chat_tail" : tactic => `(tactic|
  (delta chatTableTail chatCheckedPC chatReq X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [← Array.findSome?_toList]
   decide +kernel))

private theorem observeHaltIsF4 :
    ([0x4063a8, 0x4063c5, 0x4063d1, 0x4063ea, 0x4063f6, 0x406400,
      0x40640a, 0x406421, 0x40644e, 0x406473, 0x406499, 0x4064fb,
      0x406514, 0x40651b, 0x406655, 0x406774, 0x4068bb, 0x4068c7,
      0x4068cd, 0x4068fb, 0x40692e, 0x406938, 0x406943, 0x406da0,
      0x406dde, 0x4071fa, 0x407202, 0x4074c0, 0x4074fd, 0x4079f3,
      0x407a2e, 0x407aba, 0x407ad7, 0x407ae4, 0x407afd, 0x407b09,
      0x407b13, 0x407b1d, 0x407b34, 0x407b61, 0x407b86, 0x407ba9] : List Nat).all
      (fun a => load1Section.bytes.getD (a - 0x401000) == 0xF4) = true := by
  decide +kernel

private theorem chatReq_ne_ordinary_of_observe {pc : BitVec 64}
    (h : requirement pc ≠ .ordinary) : chatReq pc ≠ .ordinary := by
  have h1 : ∀ a ∈ ([0x4063a8, 0x4063c5, 0x4063d1, 0x4063ea, 0x4063f6, 0x406400,
      0x40640a, 0x406421, 0x40644e, 0x406473, 0x406499, 0x4064fb,
      0x406514, 0x40651b, 0x406655, 0x406774, 0x4068bb, 0x4068c7,
      0x4068cd, 0x4068fb, 0x40692e, 0x406938, 0x406943, 0x406da0,
      0x406dde, 0x4071fa, 0x407202, 0x4074c0, 0x4074fd, 0x4079f3,
      0x407a2e, 0x407aba, 0x407ad7, 0x407ae4, 0x407afd, 0x407b09,
      0x407b13, 0x407b1d, 0x407b34, 0x407b61, 0x407b86, 0x407ba9] : List Nat),
      (load1Section.bytes.getD (a - 0x401000) == 0xF4) = true :=
    List.all_eq_true.mp observeHaltIsF4
  unfold requirement at h
  split at h
  all_goals first
    | exact absurd rfl h
    | (rename_i eq
       unfold chatReq
       rw [eq]
       try simp [h1 _ (by decide)]
       decide)

theorem chatCheckedPC_of_observe {pc : BitVec 64} (h : checkedPC pc = true) :
    chatCheckedPC pc = true := by
  simp only [checkedPC, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  simp only [chatCheckedPC, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
  exact ⟨h.1, h.2.imp chatReq_ne_ordinary_of_observe id⟩

theorem chatTable_of_observeTable {e : Entry KernelData} (h : table e = true) :
    chatTable e = true := by
  rw [chatTable, List.all_eq_true]
  intro off hoff
  exact chatCheckedPC_of_observe (List.all_eq_true.mp h off hoff)

theorem chatCheckedPC_of_fread {pc : BitVec 64}
    (h : ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.freadCheckedPC pc = true) :
    chatCheckedPC pc = true := by
  simp only [ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.freadCheckedPC,
    Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  simp only [chatCheckedPC, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
  refine ⟨h.1, h.2.imp ?_ id⟩
  intro hne
  unfold ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.freadReq at hne
  split at hne
  all_goals first
    | exact absurd rfl hne
    | (rename_i eq; unfold chatReq; rw [eq]; decide)

theorem chatTable_of_freadTable {e : Entry KernelData}
    (h : ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode.freadTable e = true) :
    chatTable e = true := by
  rw [chatTable, List.all_eq_true]
  intro off hoff
  exact chatCheckedPC_of_fread (List.all_eq_true.mp h off hoff)

theorem chatTable_of_formsTable {e : Entry KernelData}
    (h : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms.table e = true) :
    chatTable e = true := by
  rw [chatTable, List.all_eq_true]
  intro off hoff
  have cell := List.all_eq_true.mp h off hoff
  change (decide _ && Llama2c.Main.BuildTokenizerSampler.Forms.clean _) = true at cell
  obtain ⟨bounds, cleanPC⟩ := Bool.and_eq_true_iff.mp cell
  simp only [chatCheckedPC, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨bounds, .inr ?_⟩
  change clean (X86.Decode.selectForm features64 (window _)) = true
  cases d : X86.Decode.selectForm features64 (window (e.place.base + BitVec.ofNat 64 off)) <;>
    change Llama2c.Main.BuildTokenizerSampler.Forms.clean (X86.Decode.selectForm features64 (window _)) = true at cleanPC <;>
    rw [d] at cleanPC <;> exact cleanPC

private theorem kernelAtHalt {code : X86.UserProcess.CodeMap} {a pc : BitVec 64} {byte : UInt8}
    (linked : (a, byte) ∈ code) (addr : a = pc) (halt : byte = 0xf4) : KernelAt code pc .hlt := by
  subst pc byte
  intro x hx
  obtain rfl : x = (a, 0xf4) := List.mem_singleton.mp hx
  exact linked

private theorem sectionAddr {base : Nat} {pc : BitVec 64} (lo : base ≤ pc.toNat) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 (pc.toNat - base) = pc := by
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A HLT byte in the linked section supplies the corresponding kernel instruction. -/
private theorem kernelAt_hlt_of_byte {pc : BitVec 64}
    (lo : 0x401000 ≤ pc.toNat) (hi : pc.toNat + 15 ≤ 0x401000 + 69718)
    (isF4 : load1Section.bytes.getD (pc.toNat - 0x401000) = 0xF4) :
    KernelAt Img.code pc .hlt :=
  kernelAtHalt (code := Img.code) (a := load1Section.address + BitVec.ofNat 64 (pc.toNat - 0x401000))
    (byte := load1Section.bytes.getD (pc.toNat - 0x401000))
    (Llama2c.Main.Startup.Instruction.linkedByte _ (by omega)) (sectionAddr lo) isF4

/-- No accepted eventless `.run` step can execute a `hlt` (`0xF4`) byte in `load1Section`
    when `SIGSEGV` has its default fatal disposition (`LaunchState.Staged`). -/
theorem halt_impossible {l : Launch} {x y : State Img.image} {u : Thread KernelData} {i : StepInputs}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (_staged : LaunchState.Staged x.machine.external l.tid)
    (lo : 0x401000 ≤ x.machine.RIP.toNat) (hi : x.machine.RIP.toNat + 15 ≤ 0x401000 + 69718)
    (isF4 : load1Section.bytes.getD (x.machine.RIP.toNat - 0x401000) = 0xF4)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) : False := by
  exact ProvableZdr.Llama2c.Main.Startup.Instruction.runningNotHalted ag run
    (kernelAt_hlt_of_byte lo hi isF4) (step_next go).1

private inductive ExtraLockKind where
  | cmpxchg | xchg1
  deriving DecidableEq

private def ExtraLockKind.form : ExtraLockKind → X86.Syntax.Form
  | .cmpxchg => .CMPXCHG_LOCK_MEMv_GPRv
  | .xchg1 => .XCHG_MEMv_GPRv_1

private def extraLockKind : Except String X86.Syntax.Form → Option ExtraLockKind
  | .ok .CMPXCHG_LOCK_MEMv_GPRv => some .cmpxchg
  | .ok .XCHG_MEMv_GPRv_1 => some .xchg1
  | _ => none

private theorem extraForm_of_kind {d k} (h : extraLockKind d = some k) : d = .ok k.form := by
  unfold extraLockKind at h
  split at h <;> cases h <;> rfl

local macro "extra_lock_decode" k:term : tactic => `(tactic|
  (apply extraForm_of_kind (k := $k)
   delta X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [← Array.findSome?_toList]
   decide +kernel))

private theorem ripLocked {s : KernelState} {pc addr : BitVec 64} {f : X86.Syntax.Form}
    (rip : s.RIP = pc) (bytes : fetchBytes s = window pc)
    (dec : X86.Decode.selectForm features64 (window pc) = .ok f)
    (address : ∀ regs, lockedAccess? f (window pc) regs pc = some (addr, 4))
    (line : inCacheLine addr 4 = true) : Decoded s := by
  refine ⟨f, bytes ▸ dec, ?_⟩
  unfold AllowedIn allowedAt lockRuleAllows
  rw [bytes, show (Machine.ThreadContext.capture s).RIP = pc from rip, address]
  simp only [line, Bool.or_true]

private theorem baseLocked {s : KernelState} {pc : BitVec 64} {f : X86.Syntax.Form} {n off : Nat}
    (rip : s.RIP = pc) (bytes : fetchBytes s = window pc)
    (dec : X86.Decode.selectForm features64 (window pc) = .ok f)
    (address : ∀ regs, lockedAccess? f (window pc) regs pc = some (regs n + BitVec.ofNat 64 off, 4))
    (line : InLine (gprOf s n + BitVec.ofNat 64 off) 4) : Decoded s := by
  refine ⟨f, bytes ▸ dec, ?_⟩
  unfold AllowedIn allowedAt lockRuleAllows
  rw [bytes, show (Machine.ThreadContext.capture s).RIP = pc from rip, address]
  simp only [inCacheLine, cacheLineBytes, beq_iff_eq.mpr line, Bool.or_true]

private theorem ordinaryDecoded {pc s} (bytes : fetchBytes s = window pc)
    (normal : clean (X86.Decode.selectForm features64 (window pc)) = true) : Decoded s := by
  cases eq : X86.Decode.selectForm features64 (window pc) with
  | error _ => rw [eq] at normal; contradiction
  | ok f =>
    rw [eq] at normal
    exact ⟨f, bytes ▸ eq, by simp only [AllowedIn, allowedAt, show (!Forbidden f) = true from normal, Bool.true_or]⟩

private theorem dec_0x401051 :
    X86.Decode.selectForm features64 (window 0x401051) = .ok .CMPXCHG_LOCK_MEMv_GPRv := by
  extra_lock_decode ExtraLockKind.cmpxchg

private theorem dec_0x408e39 :
    X86.Decode.selectForm features64 (window 0x408e39) = .ok .CMPXCHG_LOCK_MEMv_GPRv := by
  extra_lock_decode ExtraLockKind.cmpxchg

private theorem dec_0x408e71 :
    X86.Decode.selectForm features64 (window 0x408e71) = .ok .XCHG_MEMv_GPRv_1 := by
  extra_lock_decode ExtraLockKind.xchg1

private theorem dec_0x40ede1 :
    X86.Decode.selectForm features64 (window 0x40ede1) = .ok .CMPXCHG_LOCK_MEMv_GPRv := by
  extra_lock_decode ExtraLockKind.cmpxchg

private theorem dec_0x40ee09 :
    X86.Decode.selectForm features64 (window 0x40ee09) = .ok .CMPXCHG_LOCK_MEMv_GPRv := by
  extra_lock_decode ExtraLockKind.cmpxchg

private theorem dec_0x40ee14 :
    X86.Decode.selectForm features64 (window 0x40ee14) = .ok .CMPXCHG_LOCK_MEMv_GPRv := by
  extra_lock_decode ExtraLockKind.cmpxchg

private theorem dec_0x40ee63 :
    X86.Decode.selectForm features64 (window 0x40ee63) = .ok .XCHG_MEMv_GPRv_1 := by
  extra_lock_decode ExtraLockKind.xchg1

local macro "resolve_extra_base" pc:ident rip:ident bytes:ident valid:ident
    address:num base:num disp:num decThm:ident : tactic => `(tactic|
  (by_cases here : $pc = $address
   case pos =>
     subst here
     apply baseLocked (pc := $address) (n := $base) (off := $disp)
       $rip $bytes $decThm _ (by
         have hv := $valid $base $disp (by unfold chatReq; rfl)
         exact hv)
     intro regs
     change some (regs $base + 0 + BitVec.ofNat 64 $disp, 4) = _
     have zero : regs $base + 0 = regs $base := BitVec.add_zero _
     exact congrArg (fun v => some (v + BitVec.ofNat 64 $disp, 4)) zero))

local macro "resolve_obs_base" pc:ident rip:ident bytes:ident valid:ident
    address:num base:num disp:num : tactic => `(tactic|
  (by_cases here : $pc = $address
   case pos =>
     subst here
     exact Observe.decoded $rip $bytes (by decide +kernel)
       ($valid $base $disp (by unfold chatReq; rfl))))

/-- Decode any `chatCheckedPC` instruction: ordinary, RIP-relative lock, base-register lock,
    or `hlt` (impossible on an accepted eventless `.run`). -/
theorem chatDecoded {l : Launch} {x y : State Img.image} {u : Thread KernelData} {i : StepInputs}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (staged : LaunchState.Staged x.machine.external l.tid)
    (checked : chatCheckedPC x.machine.RIP = true)
    (validLock : ∀ base off, chatReq x.machine.RIP = .locked base off →
      InLine (gprOf x.machine base + BitVec.ofNat 64 off) 4)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) :
    Decoded x.machine := by
  obtain ⟨bounds, ok⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨lo, hi⟩ := of_decide_eq_true bounds
  have bytes := fetch ag run lo hi
  generalize hpc : x.machine.RIP = pc at lo hi bytes ok validLock
  resolve_obs_base pc hpc bytes validLock 0x406542 3 28
  resolve_obs_base pc hpc bytes validLock 0x406797 9 0
  resolve_obs_base pc hpc bytes validLock 0x406916 3 28
  resolve_obs_base pc hpc bytes validLock 0x406dc7 9 0
  resolve_obs_base pc hpc bytes validLock 0x40c5a2 7 0
  resolve_obs_base pc hpc bytes validLock 0x40c5ca 7 0
  resolve_obs_base pc hpc bytes validLock 0x40c5ef 7 0
  resolve_obs_base pc hpc bytes validLock 0x40c610 7 0
  resolve_obs_base pc hpc bytes validLock 0x40c64f 7 0
  resolve_extra_base pc hpc bytes validLock 0x40ede1 2 0x8c dec_0x40ede1
  resolve_extra_base pc hpc bytes validLock 0x40ee09 7 0 dec_0x40ee09
  resolve_extra_base pc hpc bytes validLock 0x40ee14 7 0 dec_0x40ee14
  resolve_extra_base pc hpc bytes validLock 0x40ee63 2 0x8c dec_0x40ee63
  by_cases h1 : pc = 0x401051
  · subst h1
    exact ripLocked (addr := 0x417328) hpc bytes dec_0x401051 (fun _ => rfl) (by decide +kernel)
  by_cases h2 : pc = 0x408e39
  · subst h2
    exact ripLocked (addr := 0x4172ac) hpc bytes dec_0x408e39 (fun _ => rfl) (by decide +kernel)
  by_cases h3 : pc = 0x408e71
  · subst h3
    exact ripLocked (addr := 0x4172ac) hpc bytes dec_0x408e71 (fun _ => rfl) (by decide +kernel)
  have cases_ : chatReq pc = .ordinary ∨
      load1Section.bytes.getD (pc.toNat - 0x401000) = 0xF4 := by
    unfold chatReq
    split
    all_goals first
      | (exfalso; solve_by_elim [BitVec.eq_of_toNat_eq])
      | (by_cases hf4 : load1Section.bytes.getD (pc.toNat - 0x401000) == 0xF4
         · exact .inr (beq_iff_eq.mp hf4)
         · simp [hf4])
  rcases cases_ with hord | isF4
  · rw [hord] at ok
    exact ordinaryDecoded bytes (by simpa using ok)
  · exact (halt_impossible ag run staged (hpc ▸ lo) (hpc ▸ hi) (hpc ▸ isF4) go).elim

private theorem finiShutdownDecode :
    ProvableZdr.Llama2c.Main.Exit.shutdownDecode 0x412053 = true ∧
    ProvableZdr.Llama2c.Main.Exit.shutdownDecode 0x412054 = true ∧
    ProvableZdr.Llama2c.Main.Exit.shutdownDecode 0x412055 = true := by
  delta ProvableZdr.Llama2c.Main.Exit.shutdownDecode
    ProvableZdr.Llama2c.Main.Startup.Instruction.ordinary
    X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

/-- Every instruction in `_fini` (`0x412053..0x412055`) is observed via `EndObserved.shutdownObservedAt`. -/
theorem finiObserved {l : Launch} {x : State Img.image} {u : Thread KernelData}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (fnEq : u.fn = "_fini") (i : StepInputs) :
    Observed l x.machine (.run i) := by
  obtain ⟨e, found, rip⟩ := (running_relation ag run).boundary.rip
  have known : Img.image.entry "_fini" = some ⟨Fn._fini.fn, place__fini⟩ := rfl
  rw [fnEq] at found
  cases Option.some.inj (known.symm.trans found)
  let j := Fn._fini.code.firsts.get u.label + u.index
  have pcAt : Thread.pc Img.image u = some (place__fini.pc Fn._fini.code j) := by
    change (Img.image.entry u.fn).map _ = _
    rw [fnEq, known]; rfl
  have offMem := List.mem_cons.mpr (ProvableZdr.Linux.Decode.get_mem_vals Fn._fini.code.offsets j)
  have offCases : Fn._fini.code.offsets.get j = 0 ∨ Fn._fini.code.offsets.get j = 1 ∨
      Fn._fini.code.offsets.get j = 2 := by
    have all3 : (0 :: ProvableZdr.Linux.Decode.tableVals Fn._fini.code.offsets).all
        (fun k => k == 0 || k == 1 || k == 2) = true := by decide +kernel
    have h := List.all_eq_true.mp all3 _ offMem
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  rcases offCases with h0 | h1 | h2
  · have heq : place__fini.pc Fn._fini.code j = 0x412053 := by
      unfold Placement.pc; rw [h0]; decide +kernel
    rw [heq] at pcAt
    exact Llama2c.Main.Exit.shutdownObservedAt ag run pcAt (by decide) (by decide) finiShutdownDecode.1 i
  · have heq : place__fini.pc Fn._fini.code j = 0x412054 := by
      unfold Placement.pc; rw [h1]; decide +kernel
    rw [heq] at pcAt
    exact Llama2c.Main.Exit.shutdownObservedAt ag run pcAt (by decide) (by decide) finiShutdownDecode.2.1 i
  · have heq : place__fini.pc Fn._fini.code j = 0x412055 := by
      unfold Placement.pc; rw [h2]; decide +kernel
    rw [heq] at pcAt
    exact Llama2c.Main.Exit.shutdownObservedAt ag run pcAt (by decide) (by decide) finiShutdownDecode.2.2 i

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
