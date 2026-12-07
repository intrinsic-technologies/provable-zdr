import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlags
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4005f0
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4003d0
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Census.Prov.WrapperHistory
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4History

/-! # The truncating `open`'s result at gate_cleanup's tests

`open_once` (`0x4003d0`) loads flags `0x80201`, issues `open` at `0x4003e6` and returns at
`0x4003e8`. gate_cleanup calls it at `0x4008c9` and `0x400900` and tests the result:
* `0x4008ce test rax,rax`, then `0x4008d1 js 0x4008e6`;
* `0x4008e6 lea`, `0x4008eb lea`, `0x4008f0 jmp 0x40090a`;
* `0x400905 test rax,rax`, then `0x400908 jns 0x4008d3`;
* `0x40090a cmp rax,-2`, then `0x40090e jne`.

Along this window, PID 1's shown context holds RAX = the result of a completed PID-1 `open` with
flags `0x80201` recorded in the history (`OpenShown`).
* The completion at `0x4003e8` records the call (`open_complete`). The flags come from the
  issuing state: the entry's return point names `0x4003e6`, and `registersAtIssue` gives RSI
  there (`openEntryFlags`).
* The RET at `0x4003e8` keeps RAX. Only the two calls of `open_once` return into the window.
* The window's own instructions keep RAX. The TESTs set SF to its sign, and the CMP sets ZF iff
  RAX = -2.

So at the tests (`openResultTested_of`): a clear SF at `js`/`jns` reads a non-negative result,
and a set ZF at `jne 0x40090e` reads -2. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine X86 X86Proofs
open CallSetup Census Census.Prov

/-- A completed PID-1 `open` with flags `0x80201` in `h` that returned `r`. -/
def OpenRec (h : List Edge) (r : BitVec 64) : Prop :=
  ∃ pre e post c, h = pre ++ e :: post ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
    c.args.arg2 = 0x80201 ∧ c.result = some r.toInt

theorem OpenRec.snoc {h r} (rec : OpenRec h r) (e : Edge) : OpenRec (h ++ [e]) r := by
  obtain ⟨pre, x, post, c, split, rest⟩ := rec
  exact ⟨pre, x, post ++ [e], c, by rw [split]; simp, rest⟩

/-- The window PCs where RAX holds the result. -/
def resultPCs : List Nat := [0x4003e8, 0x4008ce, 0x400905, 0x4008e6, 0x4008eb, 0x4008f0, 0x40090a]

/-- The whole window. -/
def openWindow : List Nat := resultPCs ++ [0x4008d1, 0x400908, 0x40090e]

/-- PID 1's context in the window. -/
structure OpenCtx (h : List Edge) (ctx : ThreadContext) : Prop where
  result : ctx.RIP.toNat ∈ resultPCs → OpenRec h (ctx.get .rax)
  signed : ctx.RIP.toNat ∈ [0x4008d1, 0x400908] → OpenRec h (ctx.get .rax) ∧ sf ctx = (ctx.get .rax).msb
  compared : ctx.RIP.toNat = 0x40090e → ∃ r, OpenRec h r ∧ (zf ctx = true → r = 0xfffffffffffffffe)

def OpenShown (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → OpenCtx h ctx

theorem OpenCtx.outside {h ctx} (out : ctx.RIP.toNat ∉ openWindow) : OpenCtx h ctx := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩ <;> simp [openWindow, resultPCs] at out m ⊢ <;> omega

theorem OpenCtx.atResult {h ctx} (ip : ctx.RIP.toNat ∈ resultPCs) (rec : OpenRec h (ctx.get .rax)) :
    OpenCtx h ctx := by
  refine ⟨fun _ => rec, fun m => ?_, fun m => ?_⟩ <;> simp [resultPCs] at ip m <;> omega

theorem OpenCtx.atSigned {h ctx} (ip : ctx.RIP.toNat ∈ [0x4008d1, 0x400908]) (rec : OpenRec h (ctx.get .rax))
    (sign : sf ctx = (ctx.get .rax).msb) : OpenCtx h ctx := by
  refine ⟨fun m => ?_, fun _ => ⟨rec, sign⟩, fun m => ?_⟩ <;> simp [resultPCs] at ip m <;> omega

theorem OpenCtx.atCompared {h ctx r} (ip : ctx.RIP.toNat = 0x40090e) (rec : OpenRec h r)
    (eq : zf ctx = true → r = 0xfffffffffffffffe) : OpenCtx h ctx := by
  refine ⟨fun m => ?_, fun m => ?_, fun _ => ⟨r, rec, eq⟩⟩ <;> simp [resultPCs] at m <;> omega

theorem OpenCtx.snoc {h ctx} (old : OpenCtx h ctx) (e : Edge) : OpenCtx (h ++ [e]) ctx := by
  refine ⟨fun m => (old.result m).snoc e, fun m => ⟨(old.signed m).1.snoc e, (old.signed m).2⟩,
    fun m => ?_⟩
  obtain ⟨r, rec, eq⟩ := old.compared m
  exact ⟨r, rec.snoc e, eq⟩

/-! ### The flags of the truncating open -/

private theorem retPC_nat {pc : BitVec 64} (ret : pc + 2 = (0x4003e8 : BitVec 64)) :
    pc.toNat = 0x4003e6 := by
  have e := congrArg BitVec.toNat ret
  have two : (2 : BitVec 64).toNat = 2 := rfl
  rw [BitVec.toNat_add, two] at e
  have lt := pc.isLt
  change (pc.toNat + 2) % 2 ^ 64 = 0x4003e8 at e
  omega

/-- A saved PID-1 entry returning to `0x4003e8` carries flags `0x80201`: it was issued at
`open_once`'s `SYSCALL` (`0x4003e6`), where RSI is `0x80201` (`registersAtIssue`). -/
theorem openEntryFlags {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {task : Task} {entry : SyscallEntry} (found : s.external.task? pid1 = some task)
    (saved : task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait)
    (rp : entry.returnPoint.rip = 0x4003e8) :
    (Engine.syscallArguments entry.context).arg2 = 0x80201 := by
  obtain ⟨pre, issue, delay, interval⟩ := Contracts.Reply.entry_interval inv.reached
    (entry := entry) ⟨_, found, saved⟩
  obtain ⟨prior, snapshot⟩ := inv.prefix pre.length issue (by simp [interval.split])
  have source : Invariant installed pre issue.before prior := by simpa [interval.split] using snapshot
  have held := (src.past interval.split).1
  obtain ⟨pc, recorded, ret⟩ := interval.issuedSaved source held.1
  obtain ⟨i, run, selected, rip⟩ := CallSetup.parentInstruction_source recorded
  have at6 : issue.before.RIP.toNat = 0x4003e6 := by rw [rip]; exact retPC_nat (ret.symm.trans rp)
  have issued : Pid1Phase.Issued issue.before entry := by
    rcases Census.pid1_run_row_or_syscall source selected (run ▸ interval.step) with ordinary |
      ⟨t, entry', hit, issued, data⟩
    · obtain ⟨_, hit, saved⟩ := interval.after
      exact (interval.before ⟨_, ordinary.task ▸ hit, saved⟩).elim
    · obtain ⟨t', hit', after | ⟨_, after⟩⟩ := interval.after
      · cases Option.some.inj (hit'.symm.trans hit)
        cases Task.Phase.syscall.inj (after.symm.trans issued)
        exact data
      · cases Option.some.inj (hit'.symm.trans hit)
        rw [issued] at after
        contradiction
  obtain ⟨_, _, _, _, regs⟩ := registersAtIssue (b := (0x4003e6, Wrappers.pre4003e6))
    (by decide +kernel) source held.2.transfers
    (fun e mem => src.prefixMachine e (interval.split ▸ List.mem_append_left _ mem)) selected at6
  rw [issued.arguments]
  exact regs .rsi

/-! ### The completion -/

private theorem row_open : ∀ r ∈ Coverage.syscallRows, r.1 = 0x4003e6 → r.2 = 2 := by decide +kernel

/-- The edge that completes a saved PID-1 entry returning to `0x4003e8` and shows PID 1's context
records the truncating `open` with RAX as its result. -/
theorem open_complete {h : List Edge} {e : Edge} {w : Cursor} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (machines : ∀ x ∈ h, MachineInv x.before) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    {task : Task} {entry : SyscallEntry} (found : e.before.external.task? pid1 = some task)
    (carry : Coverage.Carries task.phase entry) (rp : entry.returnPoint.rip = 0x4003e8)
    {ctx : ThreadContext} (vis : Control.scrubContext e.after = some ctx) :
    OpenRec (h ++ [e]) (ctx.get .rax) := by
  obtain ⟨q, _, back, row, _⟩ := entry_row mi found carry
  have q6 : q.toNat = 0x4003e6 := retPC_nat (back.symm.trans rp)
  have nr : (Engine.syscallNumber entry.context).toNat = 2 := row_open _ row q6
  -- A record on this edge for PID 1 is the call of `entry`.
  have finish : ∀ c, e.call = some c → c.tid = pid1 →
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) →
      OpenRec (h ++ [e]) (ctx.get .rax) := by
    intro c call who saved
    obtain ⟨task', entry', found', carry', cnr, args, res⟩ := pid1_record_entry call who
    rw [found] at found'
    cases Option.some.inj found'
    have same : entry' = entry := by
      rcases saved with phase | ⟨wait, phase⟩ <;> rw [phase] at carry'
      · rcases carry' with e' | ⟨_, e'⟩ | ⟨_, e'⟩ <;> cases e'
        rfl
      · rcases carry' with e' | ⟨_, e'⟩ | ⟨_, e'⟩ <;> cases e'
        rfl
    subst same
    have flags : (Engine.syscallArguments entry'.context).arg2 = 0x80201 := by
      exact openEntryFlags inv src found saved rp
    rw [scrub_callValue vis] at res
    exact ⟨h, e, [], c, rfl, call, who, cnr.trans nr, args ▸ flags, res⟩
  obtain ⟨s, d, u, es⟩ := e
  dsimp only at *
  rcases carry with phase | ⟨wt, phase⟩ | ⟨code, phase⟩
  · have cur := KfFields.PendingCurrent.of_prefix inv machines found phase
    rcases (privconst% ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWait
        ProvableZdr.Gate.Proof.Sub.MTruncate.pending_record) inv mi cur found phase step with
      ⟨c, call, who⟩ | dark
    · exact finish c call who (.inl phase)
    · rw [dark] at vis; cases vis
  · by_cases res : ∃ a, d = .resume pid1 a
    · obtain ⟨a, rfl⟩ := res
      cases hc : Edge.call ⟨s, .resume pid1 a, u, es⟩ with
      | none =>
        unfold Edge.call at hc
        simp [found, phase, bind, Option.bind] at hc
      | some c =>
        obtain ⟨who, _⟩ := Contracts.Attempt.call_resume rfl hc
        exact finish c hc who (.inr ⟨wt, phase⟩)
    · obtain ⟨next, found', carry'⟩ := Extra.KernelStop.wait4_blocked_kept_of_handlers
        Extra.KernelStop.Wait4Handler.native_handlers
        inv src step found phase (fun a eq => res ⟨a, eq⟩)
      exact (scrub_not_carries vis found' carry').elim
  · have saved := mi.pid1Ctx.2 task found
    rw [phase] at saved
    exact saved.elim

/-! ### The steps -/

theorem openShown_boot {b s} (loaded : sBoot installed gateElf b = some s) : OpenShown [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  intro ctx vis
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  apply OpenCtx.outside
  change s.RIP.toNat ∉ _
  rw [bm.entry]
  decide

private theorem syscall_open_nat : ∀ p ∈ syscallPCs.map BitVec.toNat, p + 2 ∈ openWindow → p = 0x4003e6 := by
  decide +kernel

/-- An edge that is not a PID-1 instruction keeps `OpenShown`. -/
theorem openShown_other (machine : Receive.ReachedMachineInv)
    (facts : ∀ {h s w}, Invariant installed h s w → SourceFacts h s) {h s w d u es}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (notOwn : ¬ ∃ i, d = .run i ∧ Control.selected s) (held : OpenShown h s) :
    OpenShown (h ++ [⟨s, d, u, es⟩]) u := by
  have mi := machine inv
  obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step
    (fun i eq sel => notOwn ⟨i, eq, sel⟩)
  intro ctx vis
  rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carry, rfl⟩
  · exact (held _ old).snoc _
  · by_cases inW : (entry.complete v).RIP.toNat ∈ openWindow
    · obtain ⟨q, site, back, _, _⟩ := entry_row mi found carry
      have rp : (entry.complete v).RIP = BitVec.add q 2 := back
      have q6 := syscall_open_nat _ (List.mem_map_of_mem site)
        (by rw [← syscallRet_toNat site, ← rp]; exact inW)
      have rp' : entry.returnPoint.rip = 0x4003e8 := by
        rw [back]; apply BitVec.eq_of_toNat_eq; rw [syscallRet_toNat site, q6]; rfl
      have ip : (entry.complete v).RIP.toNat ∈ resultPCs := by
        rw [rp, syscallRet_toNat site, q6]; decide
      exact OpenCtx.atResult ip (open_complete (e := ⟨s, d, u, es⟩) inv (facts inv)
        (machines_of_inv machine inv) mi step found carry rp' vis)
    · exact OpenCtx.outside inW

private theorem cont_open : ∀ row ∈ gateCallSites, row.pc.toNat + row.form.length ∈ openWindow →
    (row.pc.toNat = 0x4008c9 ∨ row.pc.toNat = 0x400900) ∧ row.form.length = 5 := by
  decide +kernel

private theorem not_ret_open : ∀ p ∈ Wrappers.pre4003e6.map Instruction.pc ++ [0x4003e6],
    Qemu.image.byte (0x23000 + (p - 0x400000)) ≠ 0xc3 := by decide +kernel

private theorem crypto_open : ∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ∉ openWindow := by decide +kernel

private theorem reached_open : ∀ n ∈ openWindow, ReleasePC.reached n = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem sweep_open : All.allEntries.all (Pid1Entries.FileAt.intoOk
    [0x4008ce, 0x4008d1, 0x4008e6, 0x4008eb, 0x4008f0, 0x400905, 0x400908, 0x40090a] openWindow) = true := by
  decide +kernel

/-- A selected PID-1 instruction keeps `OpenShown`. -/
theorem openShown_run (p : Pid1Entries.MainStackPremises) {h s w i u es}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (held : OpenShown h s) :
    OpenShown (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have atS : OpenCtx h (ThreadContext.capture s) := held _ (Control.activeContext active.1 active.2)
  intro ctx vis
  have selU : Control.selected u := own_selected inv active step vis
  rw [Control.activeContext selU.1 selU.2] at vis
  cases Option.some.inj vis
  have keepRax {pc : Nat} {assigned : List Syntax.Reg} (spec : Sub.Kept.RegSpec pc assigned)
      (ip : s.RIP.toNat = pc) (notIn : Syntax.Reg.rax ∉ assigned) :
      (ThreadContext.capture u).get .rax = (ThreadContext.capture s).get .rax := by
    rw [capture_get, capture_get]
    exact spec inv active ip step .rax notIn
  have resultAt {pc : Nat} (ip : s.RIP.toNat = pc) (mem : pc ∈ resultPCs) :
      OpenRec h ((ThreadContext.capture s).get .rax) :=
    atS.result (by change s.RIP.toNat ∈ _; rw [ip]; exact mem)
  have signedAt {pc : Nat} (ip : s.RIP.toNat = pc) (mem : pc ∈ [0x4008d1, 0x400908]) :=
    atS.signed (by change s.RIP.toNat ∈ _; rw [ip]; exact mem)
  have toNat_of {x : BitVec 64} {n : Nat} (e : x = BitVec.ofNat 64 n) (lt : n < 2 ^ 64) : x.toNat = n := by
    rw [e]; exact Nat.mod_eq_of_lt lt
  -- `test rax,rax`
  have tested {pc next : Nat} (row : GateEffectSite) (rowPc : row.pc = BitVec.ofNat 64 pc)
      (spec : Sub.Kept.RegSpec pc []) (ip : s.RIP = BitVec.ofNat 64 pc) (lt : pc < 2 ^ 64)
      (mem : pc ∈ resultPCs) (nextU : u.RIP.toNat = next) (nextMem : next ∈ [0x4008d1, 0x400908])
      (sfEq : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb) :
      OpenCtx (h ++ [⟨s, .run i, u, es⟩]) (ThreadContext.capture u) := by
    have ipN := toNat_of ip lt
    have rax := keepRax spec ipN (by simp)
    refine OpenCtx.atSigned (by change u.RIP.toNat ∈ _; rw [nextU]; exact nextMem) ?_ ?_
    · rw [rax]; exact (resultAt ipN mem).snoc _
    · change (StatusFlags.ofRFLAGS u.RFLAGS).SF = _
      rw [sfEq, BitVec.and_self, rax, capture_get]
  by_cases ce : s.RIP = 0x4008ce
  · obtain ⟨_, _, next, _⟩ := F4005f0.step4008ce inv active ce step
    have holds := (F4005f0.row4008ce.step m active ce step).1
    exact tested F4005f0.row4008ce rfl Sub.Kept.RegRows.R4005f0.reg4008ce ce (by decide) (by decide)
      (by rw [next]) (by decide) holds.flags.2.2.2.2.1
  by_cases c05 : s.RIP = 0x400905
  · obtain ⟨_, _, next, _⟩ := F4005f0.step400905 inv active c05 step
    have holds := (F4005f0.row400905.step m active c05 step).1
    exact tested F4005f0.row400905 rfl Sub.Kept.RegRows.R4005f0.reg400905 c05 (by decide) (by decide)
      (by rw [next]) (by decide) holds.flags.2.2.2.2.1
  by_cases d1 : s.RIP = 0x4008d1
  · obtain ⟨_, gpr, fl, rip⟩ := jcc8_exec (p := 0x4008d1) (cc := 8) (d := 0x13) (T := 0x4008e6)
      (F := 0x4008d3) m active d1 (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) step
    split at rip
    · have rax := keepRax Sub.Kept.RegRows.R4005f0.reg4008d1 (toNat_of d1 (by decide)) (by simp)
      refine OpenCtx.atResult (by change u.RIP.toNat ∈ _; rw [rip]; decide) ?_
      rw [rax]
      exact (signedAt (toNat_of d1 (by decide)) (by decide)).1.snoc _
    · apply OpenCtx.outside
      change u.RIP.toNat ∉ _
      rw [rip]; decide
  by_cases c08 : s.RIP = 0x400908
  · obtain ⟨_, gpr, fl, rip⟩ := jcc8_exec (p := 0x400908) (cc := 9) (d := 0xc9) (T := 0x4008d3)
      (F := 0x40090a) m active c08 (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) step
    split at rip
    · apply OpenCtx.outside
      change u.RIP.toNat ∉ _
      rw [rip]; decide
    · have rax := keepRax Sub.Kept.RegRows.R4005f0.reg400908 (toNat_of c08 (by decide)) (by simp)
      refine OpenCtx.atResult (by change u.RIP.toNat ∈ _; rw [rip]; decide) ?_
      rw [rax]
      exact (signedAt (toNat_of c08 (by decide)) (by decide)).1.snoc _
  by_cases e6 : s.RIP = 0x4008e6
  · obtain ⟨_, _, next, _⟩ := F4005f0.step4008e6 inv active e6 step
    have rax := keepRax Sub.Kept.RegRows.R4005f0.reg4008e6 (toNat_of e6 (by decide)) (by simp)
    refine OpenCtx.atResult (by change u.RIP.toNat ∈ _; rw [next]; decide) ?_
    rw [rax]
    exact (resultAt (toNat_of e6 (by decide)) (by decide)).snoc _
  by_cases eb : s.RIP = 0x4008eb
  · obtain ⟨_, _, next, _⟩ := F4005f0.step4008eb inv active eb step
    have rax := keepRax Sub.Kept.RegRows.R4005f0.reg4008eb (toNat_of eb (by decide)) (by simp)
    refine OpenCtx.atResult (by change u.RIP.toNat ∈ _; rw [next]; decide) ?_
    rw [rax]
    exact (resultAt (toNat_of eb (by decide)) (by decide)).snoc _
  by_cases f0 : s.RIP = 0x4008f0
  · obtain ⟨_, _, _, rip⟩ := jcc_step (.jmp8 0x18) m active (by rw [f0]; decide) (by rw [f0]; decide)
      (by rw [f0]; decide +kernel) step
    have rax := keepRax Sub.Kept.RegRows.R4005f0.reg4008f0 (toNat_of f0 (by decide)) (by simp)
    refine OpenCtx.atResult (by change u.RIP.toNat ∈ _; rw [rip, f0]; decide) ?_
    rw [rax]
    exact (resultAt (toNat_of f0 (by decide)) (by decide)).snoc _
  by_cases ca : s.RIP = 0x40090a
  · obtain ⟨_, _, next, _⟩ := F4005f0.step40090a inv active ca step
    have holds := (F4005f0.row40090a.step m active ca step).1
    have zf' : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
        (cmpSpec (s.regValue .rax) ((0xfe : BitVec 8).signExtend 64)).ZF := holds.flags.2.2.2.1
    rw [cmpSpec_ZF] at zf'
    have rax := keepRax Sub.Kept.RegRows.R4005f0.reg40090a (toNat_of ca (by decide)) (by simp)
    refine OpenCtx.atCompared (by change u.RIP.toNat = _; rw [next]; rfl)
      ((resultAt (toNat_of ca (by decide)) (by decide)).snoc _) ?_
    intro z
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true at z
    rw [zf'] at z
    rw [capture_get]
    exact (beq_iff_eq.mp z).trans (by decide)
  by_cases out : u.RIP.toNat ∉ openWindow
  · exact OpenCtx.outside out
  have tg : u.RIP.toNat ∈ openWindow := Decidable.of_not_not out
  rcases into_ret p _ _ sweep_open reached_open crypto_open inv active step selU tg with
    src | ⟨f, tail, cs, urip, ret⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at src
    have bv {n : Nat} (lt : n < 2 ^ 64) (e : s.RIP.toNat = n) : s.RIP = BitVec.ofNat 64 n :=
      BitVec.eq_of_toNat_eq (by rw [e]; exact (Nat.mod_eq_of_lt lt).symm)
    rcases src with e | e | e | e | e | e | e | e
    · exact (ce (bv (by decide) e)).elim
    · exact (d1 (bv (by decide) e)).elim
    · exact (e6 (bv (by decide) e)).elim
    · exact (eb (bv (by decide) e)).elim
    · exact (f0 (bv (by decide) e)).elim
    · exact (c05 (bv (by decide) e)).elim
    · exact (c08 (bv (by decide) e)).elim
    · exact (ca (bv (by decide) e)).elim
  have mem : f ∈ callStack h := by rw [cs]; exact List.mem_cons_self
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin mem
  have cn := cont_toNat len
  obtain ⟨row, member, pcEq, lenEq⟩ := gateCallSite_of_length len
  have hit : row.pc.toNat + row.form.length ∈ openWindow := by
    rw [← pcEq, lenEq, ← cn, ← urip]
    exact tg
  obtain ⟨site, flen⟩ := cont_open row member hit
  have uRIP : u.RIP.toNat = f.edge.before.RIP.toNat + 5 := by rw [urip, cn, ← lenEq, flen]
  have back : s.RIP = 0x4003e8 := by
    have wrap {pc : Nat} (siteF : f.edge.before.RIP.toNat = pc)
        (direct : gateCallLength pc = some 5)
        (dest : relativeBranchAt pc = some (wrapperEntryPC (0x4003e6, Wrappers.pre4003e6))) :
        s.RIP = 0x4003e8 := by
      obtain ⟨vis', _⟩ := wrapperFrame (b := (0x4003e6, Wrappers.pre4003e6)) (by decide) inv
        (machines_of_inv p.machine inv) (by rw [cs]; rfl) (by rw [siteF]; exact direct)
        (by rw [siteF]; exact dest)
      have inside := (vis' _ (Control.activeContext active.1 active.2)).1
      change inWrapper _ s.RIP at inside
      rcases inside with pre | iss | back
      · exact (not_ret_open _ (List.mem_append_left _ pre) ret.2.2).elim
      · exact (not_ret_open _ (List.mem_append_right _ (List.mem_singleton.mpr iss)) ret.2.2).elim
      · exact back.trans (by decide)
    rcases site with c9 | c00
    · exact wrap (pc := 0x4008c9) (by rw [pcEq]; exact c9) (by decide +kernel) (by decide +kernel)
    · exact wrap (pc := 0x400900) (by rw [pcEq]; exact c00) (by decide +kernel) (by decide +kernel)
  have rax := keepRax Sub.Kept.RegRows.R4003d0.reg4003e8 (by rw [back]; rfl) (by simp)
  have ip : u.RIP.toNat ∈ resultPCs := by
    rw [uRIP, pcEq]
    rcases site with c9 | c00
    · rw [c9]; decide
    · rw [c00]; decide
  refine OpenCtx.atResult ip ?_
  rw [rax]
  exact (resultAt (pc := 0x4003e8) (by rw [back]; rfl) (by decide)).snoc _

/-- `OpenShown` at every reached state. -/
theorem openShown_of (p : Pid1Entries.MainStackPremises)
    (facts : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w} (inv : Invariant installed h s w) : OpenShown h s := by
  refine (History.historyOfInvariant (A := OpenShown) (fun _ loaded => openShown_boot loaded) ?_ inv).1
  intro h e held _ w source step
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    exact openShown_run p source active step held
  · exact openShown_other p.machine facts source step own held

/-- **`PauseSub.open_result_tested`** (`Machine/Cut/PauseSub.lean`), word for
word, from the main-stack premises and the source facts. The call chain premise is not used. -/
theorem openResultTested_of (p : Pid1Entries.MainStackPremises)
    (facts : ∀ {h s w}, Invariant installed h s w → SourceFacts h s) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s →
      [0x40008a] <+: Sub.Kept.callSites h →
      (((s.RIP = 0x4008d1 ∨ s.RIP = 0x400908) ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = false) ∨
        (s.RIP = 0x40090e ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true)) →
      ∃ pre e post c n, h = pre ++ e :: post ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
        c.args.arg2 = 0x80201 ∧ c.result = some n ∧ (0 ≤ n ∨ n = -2) := by
  intro h s w inv sel _ flags
  have shown := openShown_of p facts inv _ (Control.activeContext sel.1 sel.2)
  rcases flags with ⟨ip, sfz⟩ | ⟨ip, z⟩
  · have mem : (ThreadContext.capture s).RIP.toNat ∈ [0x4008d1, 0x400908] := by
      change s.RIP.toNat ∈ _
      rcases ip with e | e <;> rw [e] <;> decide
    obtain ⟨⟨pre, e, post, c, split, call, who, nr, fl, res⟩, sign⟩ := shown.signed mem
    have msb : ((ThreadContext.capture s).get .rax).msb = false := by
      rw [← sign]; exact sfz
    refine ⟨pre, e, post, c, _, split, call, who, nr, fl, res, .inl ?_⟩
    rw [BitVec.toInt_eq_toNat_of_msb msb]
    exact Int.natCast_nonneg _
  · obtain ⟨r, ⟨pre, e, post, c, split, call, who, nr, fl, res⟩, eq⟩ :=
      shown.compared (by change s.RIP.toNat = _; rw [ip]; rfl)
    refine ⟨pre, e, post, c, _, split, call, who, nr, fl, res, .inr ?_⟩
    rw [eq z]
    decide

/-- `open_result_tested` in the main proof: the main-proof main-stack premises and source facts. -/
theorem openResultTested : ∀ {h s w}, Invariant installed h s w → Control.selected s →
    [0x40008a] <+: Sub.Kept.callSites h →
    (((s.RIP = 0x4008d1 ∨ s.RIP = 0x400908) ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = false) ∨
      (s.RIP = 0x40090e ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true)) →
    ∃ pre e post c n, h = pre ++ e :: post ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
      c.args.arg2 = 0x80201 ∧ c.result = some n ∧ (0 ≤ n ∨ n = -2) :=
  openResultTested_of Pid1Entries.mainStackPremises (fun inv => Invariant.sourceFacts inv)

end ProvableZdr.Gate.Proof.Sub.MTruncate
