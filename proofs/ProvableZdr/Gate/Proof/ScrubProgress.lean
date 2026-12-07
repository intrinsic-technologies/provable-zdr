import ProvableZdr.Gate.Scrub
import ProvableZdr.Gate.Proof.ReleaseSites
import ProvableZdr.Gate.Proof.BootModel

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- PID 1's own registers on either side of a task switch. -/
def scrubContext (s : KernelState) : Option Machine.ThreadContext := do
  let t ← s.external.task? pid1
  match t.phase with
  | .user =>
    guard (s.external.current == some pid1)
    return Machine.ThreadContext.capture s
  | .parked ctx => return ctx
  | _ => none

/-- Permission-checked read in the gate's own mapped space, including while parked. -/
def gateByte (s : KernelState) (addr : Nat) : Option UInt8 := do
  let t ← s.external.task? pid1
  let space ← s.external.space? t.space
  if AddressSpace.isUserAddress addr then space.readByte? s.external.backing .read addr else none

theorem memory_byte {s addr byte} (read : gateByte s addr = some byte) :
    memory s pid1 addr 1 = some (octets [byte]) := by
  unfold gateByte at read
  cases ht : s.external.task? pid1 with
  | none => simp [ht] at read
  | some t =>
    cases hs : s.external.space? t.space with
    | none => simp [ht,hs] at read
    | some space =>
      cases user : AddressSpace.isUserAddress addr <;> simp [ht, hs, user] at read
      simp [memory, ht, hs, AddressSpace.readPrefix, user, read, octets, guard, pure, bind, Option.bind]

def filled (s : KernelState) (start stop : Nat) (byte : UInt8) : Prop :=
  ∀ addr, start ≤ addr → addr < stop → gateByte s addr = some byte

/-- Actual entry to this invocation of the leaf memset. The interval between
the saved entry and the current point has not executed memset's return. -/
def MemsetEntry (h : List Edge) (start count : Nat) (byte : UInt8) : Prop :=
  ∃ pre e tail ctx, h = pre ++ e :: tail ∧ scrubContext e.before = some ctx ∧
    ctx.RIP.toNat = ReleasePC.memsetEntry ∧ (∃ d, e.decision = .run d) ∧
    e.before.external.current = some pid1 ∧ start = (ctx.get .rdi).toNat ∧
    count = (ctx.get .rdx).toNat ∧ byte = (ctx.get .rsi).toNat.toUInt8 ∧
    ∀ edge ∈ tail, ∀ d, edge.decision = .run d → edge.before.external.current = some pid1 →
      edge.before.RIP.toNat ≠ ReleasePC.memsetRet

/-- Bytes between the current REP destination and the original region's end.
Memset has an unaligned header, a qword middle, and a byte tail. -/
def stosRemaining (ctx : Machine.ThreadContext) : Nat :=
  let pc := ctx.RIP.toNat
  let n := (ctx.get .rcx).toNat
  if pc = ReleasePC.memsetAlign then n + 8 * (ctx.get .rsi).toNat + (ctx.get .r8).toNat
  else if pc = ReleasePC.memsetWords then 8 * n + (ctx.get .r8).toNat
  else if pc = ReleasePC.recordStos then 8 * n else n

def stosWidth (pc : Nat) : Nat :=
  if pc = ReleasePC.recordStos ∨ pc = ReleasePC.memsetWords then 8 else 1

/-- Binds a prefix to its fixed release region or its particular memset entry. -/
def StosRegion (h : List Edge) (ctx : Machine.ThreadContext) (start count : Nat) (byte : UInt8) : Prop :=
  (ctx.RIP.toNat = ReleasePC.recordStos ∧ start = 0x408000 ∧ count = 0x40000 ∧ byte = 0) ∨
  (∃ site : ByteScrub, ctx.RIP = site.pc ∧ start = site.dst.toNat ∧ count = site.count ∧ byte = 0) ∨
  (ctx.RIP.toNat ∈ [ReleasePC.memsetAlign, ReleasePC.memsetWords, ReleasePC.memsetTail] ∧
    start = (ctx.get .rdx).toNat ∧ MemsetEntry h start count byte)

structure StosProgress (h : List Edge) (s : KernelState) (ctx : Machine.ThreadContext)
    (start count : Nat) (byte : UInt8) : Prop where
  region : StosRegion h ctx start count byte
  fixedPositive : (ctx.RIP.toNat = ReleasePC.recordStos ∨ ∃ site : ByteScrub, ctx.RIP = site.pc) →
    0 < (ctx.get .rcx).toNat
  forward : ctx.RFLAGS.DF = 0
  fillByte : ∀ i < stosWidth ctx.RIP.toNat, ((ctx.get .rax).toNat / 256^i).toUInt8 = byte
  lower : start ≤ (ctx.get .rdi).toNat
  remaining : (ctx.get .rdi).toNat + stosRemaining ctx = start + count
  noWrap : start + count < 2^64
  observed : filled s start (ctx.get .rdi).toNat byte
  nextReadable : (ctx.get .rcx).toNat > 0 → ∀ i < stosWidth ctx.RIP.toNat,
    (gateByte s ((ctx.get .rdi).toNat + i)).isSome = true
  readableRest : ∀ addr, (ctx.get .rdi).toNat ≤ addr → addr < start + count →
    (gateByte s addr).isSome = true

def AtPause (s : KernelState) : Prop :=
  ∃ ctx, scrubContext s = some ctx ∧ ctx.RIP.toNat ∈ ReleasePC.pauseLoop

/-- The observer accepts the final pause after a successful or ENOENT
truncation. A gate that never acquired a model file can also stop. -/
def PauseGuard (h : List Edge) (s : KernelState) : Prop :=
  let a := monitor installed ⟨h,none⟩
  s.external.fileSystem.contents.get? 7 = none ∨ (a.truncateAttempted = true ∧ a.session.phase = .paused)

/-- The last wipe instruction and pause loop may be scheduled or parked.
After SYSCALL the same obligation follows PID 1's saved entry. -/
def PauseGuardCut (s : KernelState) : Prop :=
  (∃ ctx, scrubContext s = some ctx ∧ (ctx.RIP = 0x4000a7 ∨ ctx.RIP.toNat ∈ ReleasePC.pauseLoop)) ∨
  ∃ task entry, s.external.task? pid1 = some task ∧
    (task.phase = .syscall entry ∨ task.phase = .blocked entry .pause) ∧ Engine.syscallNumber entry.context = 34

theorem PauseGuard.of_frame {h g s u} (old : PauseGuard h s)
    (inode : u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7)
    (attempted : (monitor installed ⟨g,none⟩).truncateAttempted = (monitor installed ⟨h,none⟩).truncateAttempted)
    (phase : (monitor installed ⟨g,none⟩).session.phase = (monitor installed ⟨h,none⟩).session.phase) :
    PauseGuard g u := by
  simpa only [PauseGuard,inode,attempted,phase] using old

/-- Ordinary instructions and SYSCALL entry have no call observation.
Any such edge that preserves inode 7 and the NSM log preserves the guard. -/
theorem PauseGuard.silent {h : List Edge} {e : Edge} (old : PauseGuard h e.before)
    (inode : e.after.external.fileSystem.contents.get? 7 = e.before.external.fileSystem.contents.get? 7)
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (call : e.call = none) (empty : e.events = []) : PauseGuard (h ++ [e]) e.after := by
  rcases e with ⟨s,d,u,es⟩
  change es = [] at empty
  subst es
  let e := Edge.mk s d u []
  change e.call = none at call
  change e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests at log
  have empty : e.events = [] := rfl
  have ns : installed.nsm.observe e = ([],[]) := by
    simp [installed,nsmAPI,log,guard,bind,Option.bind,failure,Alternative.failure]
  have same (a : Monitor) : observe installed a e = a := by
    simp [observe,call,empty,ns,Id.run,bind,pure,forIn]; rfl
  change PauseGuard (h ++ [e]) u
  apply old.of_frame inode <;> simp [monitor,List.foldl_append,same]

/-- Retain the prefix across interleavings, even when the gate is parked.
A terminal pause retains the full observation across subsequent kernel decisions. -/
structure ScrubProgress (h : List Edge) (s : KernelState) : Prop where
  stos : ∀ ctx, scrubContext s = some ctx → ctx.RIP.toNat ∈ ReleasePC.stos →
    ∃ start count byte, StosProgress h s ctx start count byte
  peer : ∀ pre e tail, h = pre ++ e :: tail →
    (∀ i, e.decision = .run i → e.before.external.current ≠ some pid1) →
    ∀ ctx, scrubContext e.before = some ctx → ctx.RIP.toNat ∈ ReleasePC.stos →
    ∀ start count byte, StosProgress pre e.before ctx start count byte →
      filled e.after start (ctx.get .rdi).toNat byte
  terminal : (AtPause s ∨ ∃ e ∈ h, AtPause e.before) →
    filled s ByteScrub.terminal.dst.toNat
      (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0
  pauseGuard : PauseGuardCut s → PauseGuard h s

theorem bootContext {s} (pc : s.RIP = 0x400000)
    (live : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user) :
    ∀ ctx, scrubContext s = some ctx → ctx.RIP = 0x400000 := by
  obtain ⟨t, found, user⟩ := live
  intro ctx hx
  by_cases selected : s.external.current = some pid1
  · simp [scrubContext, found, user, selected, guard, pure, bind, Option.bind] at hx
    subst ctx
    exact pc
  · simp [scrubContext, found, user, selected, guard, pure, bind, Option.bind,
      failure, Alternative.failure] at hx

theorem ScrubProgress.boot {s} (pc : s.RIP = 0x400000)
    (live : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user) : ScrubProgress [] s := by
  have entry := bootContext pc live
  constructor
  · intro ctx source site
    rw [entry ctx source] at site
    exact ((by decide : (0x400000 : BitVec 64).toNat ∉ ReleasePC.stos) site).elim
  · intro pre e tail eq
    simp at eq
  · rintro (⟨ctx, source, site⟩ | ⟨e, bad, _⟩)
    · rw [entry ctx source] at site
      exact ((by decide : (0x400000 : BitVec 64).toNat ∉ ReleasePC.pauseLoop) site).elim
    · contradiction
  · rintro (⟨ctx,found,pc⟩ | ⟨task,_,found,phase,_⟩)
    · rw [entry ctx found] at pc; exact (of_decide_eq_false (by decide) pc).elim
    · obtain ⟨parent,atParent,user⟩ := live
      cases Option.some.inj (atParent.symm.trans found)
      rw [user] at phase; rcases phase with h | h <;> contradiction

end ProvableZdr.Gate.Proof.Control
