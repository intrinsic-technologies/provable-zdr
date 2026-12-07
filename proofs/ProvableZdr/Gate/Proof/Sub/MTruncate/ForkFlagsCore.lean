import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlagsBase
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtStep
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Proof.JointHistory

import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack

/-! # PID 1's flags in the fork window: the steps

`ForkFlags.lean` without the main-stack premises. `into_ret_at` and `forkShown_run_at` take the
jump-table bounds, RET alignment and live frames at the step's source state, and
`forkShown_other_on` the machine invariants of one history, so `forkShown_src`,
`parentForkFlags_src` and `parentSkipsChildArm_src` hold at any state with source facts. Nothing here
reads the global history induction. `ForkFlags.lean` keeps the main proof's statements. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine X86 X86Proofs
open CallSetup Census Census.Prov

/-- PID 1's flag facts in the fork window. -/
structure ForkCtx (ctx : ThreadContext) : Prop where
  ret : ctx.RIP = 0x400216 → ctx.get .rax ≠ 0
  cont : ctx.RIP = 0x4037aa → ctx.get .rax ≠ 0
  tested : ctx.RIP = 0x4037ad → zf ctx = false
  signed : ctx.RIP = 0x4037b3 → zf ctx = false
  arm : ctx.RIP ≠ 0x404444

/-- Every context PID 1 shows satisfies `ForkCtx`. -/
def ForkShown (_ : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → ForkCtx ctx

theorem ForkCtx.outside {ctx : ThreadContext}
    (out : ctx.RIP.toNat ∉ [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x404444]) : ForkCtx ctx := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (rw [e] at out; exact (out (by decide)).elim)

/-- The return point of a measured `SYSCALL`, as a number. -/
theorem syscallRet_toNat {p : BitVec 64} (mem : p ∈ syscallPCs) :
    (BitVec.add p 2).toNat = p.toNat + 2 := by
  have small : ∀ q ∈ syscallPCs.map BitVec.toNat, q < 0x407000 := by decide +kernel
  have lt := small _ (List.mem_map_of_mem mem)
  show (p + 2).toNat = _
  have two : (2 : BitVec 64).toNat = 2 := rfl
  rw [BitVec.toNat_add, two]
  omega

private theorem syscall_window_nat : ∀ p ∈ syscallPCs.map BitVec.toNat, p = 0x400214 ∨
    (p + 2) ∉ [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x404444] := by
  decide +kernel

private theorem syscall_window : ∀ p ∈ syscallPCs, p = 0x400214 ∨
    (BitVec.add p 2).toNat ∉ [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x404444] := by
  intro p mem
  rcases syscall_window_nat _ (List.mem_map_of_mem mem) with e | out
  · exact .inl (BitVec.eq_of_toNat_eq e)
  · exact .inr (by rw [syscallRet_toNat mem]; exact out)

private theorem row57 : ∀ r ∈ Coverage.syscallRows, r.1 = 0x400214 → r.2 = 57 := by decide +kernel

private theorem cont_window : ∀ row ∈ gateCallSites,
    row.pc.toNat + row.form.length ∈ [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x404444] →
      row.pc.toNat = 0x4037a5 ∧ row.form.length = 5 := by decide +kernel

private theorem not_ret : ∀ p ∈ Wrappers.pre400214.map Instruction.pc ++ [0x400214],
    Qemu.image.byte (0x23000 + (p - 0x400000)) ≠ 0xc3 := by decide +kernel

set_option maxRecDepth 32768 in
private theorem sweep_window :
    All.allEntries.all (Pid1Entries.FileAt.intoOk [0x4037aa, 0x4037ad, 0x4037b3]
      [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x404444]) = true := by
  decide +kernel

/-- The machine invariant at the source of every edge of the history. -/
theorem machines_of_inv (machine : Receive.ReachedMachineInv) {h s w} (inv : Invariant installed h s w) :
    ∀ x ∈ h, MachineInv x.before := by
  intro x mem
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  obtain ⟨v, arch⟩ := inv.prefix pre.length x (by simp [split])
  have before : Invariant installed pre x.before v := by simpa [split] using arch
  exact machine before

/-! ### The steps -/

theorem forkShown_boot {b s} (loaded : sBoot installed gateElf b = some s) : ForkShown [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  intro ctx vis
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  apply ForkCtx.outside
  change s.RIP.toNat ∉ _
  rw [bm.entry]
  decide

/-- An edge that is not a PID-1 instruction shows a kept context or a completed syscall entry. -/
theorem forkShown_other (machine : Receive.ReachedMachineInv) {h s w d u es}
    (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (held : ForkShown h s) : ForkShown (h ++ [⟨s, d, u, es⟩]) u := by
  have mi := machine inv
  have machines := machines_of_inv machine inv
  obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  intro ctx vis
  rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carry, rfl⟩
  · exact held _ old
  · obtain ⟨pc, site, back, row, _⟩ := entry_row mi found carry
    have rp : (entry.complete v).RIP = BitVec.add pc 2 := back
    rcases syscall_window pc site with fork | out
    · subst fork
      have nr : (Engine.syscallNumber entry.context).toNat = 57 := row57 _ row rfl
      have nz := fork_complete_rax (e := ⟨s, d, u, es⟩) inv machines mi step found carry nr vis
      refine ⟨fun _ => nz, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
        exact absurd (rp.symm.trans e) (by decide)
    · exact ForkCtx.outside (by rw [rp]; exact out)

/-- `forkShown_other` from the machine invariants of this history. -/
theorem forkShown_other_on {h s w d u es} (mi : MachineInv s) (machines : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (held : ForkShown h s) : ForkShown (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  intro ctx vis
  rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carry, rfl⟩
  · exact held _ old
  · obtain ⟨pc, site, back, row, _⟩ := entry_row mi found carry
    have rp : (entry.complete v).RIP = BitVec.add pc 2 := back
    rcases syscall_window pc site with fork | out
    · subst fork
      have nr : (Engine.syscallNumber entry.context).toNat = 57 := row57 _ row rfl
      have nz := fork_complete_rax (e := ⟨s, d, u, es⟩) inv machines mi step found carry nr vis
      refine ⟨fun _ => nz, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
        exact absurd (rp.symm.trans e) (by decide)
    · exact ForkCtx.outside (by rw [rp]; exact out)

/-- `FileAt.into_gen`, keeping the RET instruction at the source, from the jump-table bounds, RET
alignment and live frames at the source state: a selected PID-1 instruction
that lands, selected, on one of `tgts` (none a crypto continuation) starts at one of
`srcs`, or it is a RET to the continuation of the top call frame. -/
theorem into_ret_at (srcs tgts : List Nat)
    (sweep : All.allEntries.all (Pid1Entries.FileAt.intoOk srcs tgts) = true)
    (reached : ∀ n ∈ tgts, ReleasePC.reached n = true)
    (crypto : ∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ∉ tgts)
    {h s w i u es} (bound : Census.SwitchAt h s) (aligned : Receive.Pid1RetAlignedAt h s)
    (live : LiveFrames h s) (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨
      ∃ f tail, callStack h = f :: tail ∧ u.RIP = f.continuation ∧ Pid1Phase.RetSuccessor s := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
    have hok := List.all_eq_true.mp sweep (s.RIP, kind) hmem
    refine Classical.byContradiction fun none => ?_
    have src : s.RIP.toNat ∉ srcs := fun mem => none (.inl mem)
    have srcb : srcs.contains s.RIP.toNat = false := by
      cases c : srcs.contains s.RIP.toNat with
      | false => rfl
      | true => exact (src (List.contains_iff_mem.mp c)).elim
    have hspec := hspecFn inv active rfl step
    dsimp only [Pid1Entries.FileAt.intoOk] at hok
    rw [srcb] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    have miss {n : Nat} (ok : (!tgts.contains n) = true) (at_ : u.RIP.toNat = n) : False := by
      rw [← at_, List.contains_iff_mem.mpr target] at ok
      cases ok
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := hspec
      exact Sub.Pid1Stack.noCarries_of_selected selU found (Or.inl phase)
    | ord se np =>
      obtain ⟨row, hse, hnp⟩ := hspec
      cases np with
      | fall nxt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | branch tgt fallOpt =>
        cases fallOpt with
        | none =>
          rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
          · exact miss hok (congrArg BitVec.toNat ht)
          · cases hbad
        | some fl =>
          simp only [Bool.and_eq_true] at hok
          rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
          · exact miss hok.1 (congrArg BitVec.toNat ht)
          · cases Option.some.inj hf
            exact miss hok.2 (congrArg BitVec.toNat hrip)
      | callDirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | callIndirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | rep fl =>
        simp only [Bool.and_eq_true] at hok
        rcases hnp.2.2.2 with hsame | hf
        · exact miss hok.1 (congrArg BitVec.toNat hsame)
        · exact miss hok.2 (congrArg BitVec.toNat hf)
      | switch j =>
        obtain ⟨hrip, hbound⟩ := hnp
        have hlt := bound inv active j hrip
        have one := List.all_eq_true.mp hok (j.index s).toNat (List.mem_range.mpr hlt)
        exact miss one (congrArg BitVec.toNat (hbound hlt).1)
      | ret =>
        obtain ⟨lo, hi, opcode⟩ := hnp.1
        obtain ⟨f, tail, head, slot⟩ := aligned inv active lo hi opcode
        have saved := live f (by rw [head]; exact List.mem_cons_self)
        exact none (.inr ⟨f, tail, head, hnp.2.trans (saved.stackTop_eq active slot), lo, hi, opcode⟩)
  · obtain ⟨_, _, _, hstk⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    rcases hstk with ⟨unreached, _, _⟩ | ⟨_, _, _, _, r, _, call, _, _, _, rip, _, _, _, small, _⟩
    · rw [reached _ target] at unreached
      cases unreached
    · have val : u.RIP.toNat = r := by rw [rip]; exact Nat.mod_eq_of_lt (by omega)
      exact (crypto _ call.call (val ▸ target)).elim

/-- A selected PID-1 instruction keeps `ForkShown`, from per-state premises at its source. -/
theorem forkShown_run_at {h s w i u es} (bound : Census.SwitchAt h s)
    (aligned : Receive.Pid1RetAlignedAt h s) (live : LiveFrames h s)
    (machines : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (held : ForkShown h s) :
    ForkShown (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have atS : ForkCtx (ThreadContext.capture s) := held _ (Control.activeContext active.1 active.2)
  intro ctx vis
  have selU : Control.selected u := own_selected inv active step vis
  rw [Control.activeContext selU.1 selU.2] at vis
  cases Option.some.inj vis
  by_cases aa : s.RIP = 0x4037aa
  · obtain ⟨_, _, next, _⟩ := F4011a0P09.step4037aa inv active aa step
    have holds := (F4011a0P09.row4037aa.step m active aa step).1
    have zf' := holds.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rax &&& s.regValue .rax) == 0) at zf'
    simp only [BitVec.and_self] at zf'
    have nz : s.regValue .rax ≠ 0 := by rw [← capture_get]; exact atS.cont aa
    have ne {x : BitVec 64} (e : (ThreadContext.capture u).RIP = x) (d : (0x4037ad : BitVec 64) ≠ x) :
        False := d (next.symm.trans e)
    refine ⟨fun e => (ne e (by decide)).elim, fun e => (ne e (by decide)).elim, fun _ => ?_,
      fun e => (ne e (by decide)).elim, fun e => (ne e (by decide)).elim⟩
    show (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
    rw [zf']
    exact beq_eq_false_iff_ne.mpr nz
  by_cases ad : s.RIP = 0x4037ad
  · obtain ⟨_, _, fl, rip⟩ := jcc32_exec (p := 0x4037ad) (cc := 8) (d := 0x2ae) (T := 0x403a61)
      (F := 0x4037b3) m active ad (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide) step
    have zs : zf (ThreadContext.capture s) = false := atS.tested ad
    have ne {x : BitVec 64} (e : (ThreadContext.capture u).RIP = x) (d1 : (0x403a61 : BitVec 64) ≠ x)
        (d2 : (0x4037b3 : BitVec 64) ≠ x) : False := by
      change u.RIP = x at e
      rw [rip] at e
      split at e
      · exact d1 e
      · exact d2 e
    refine ⟨fun e => (ne e (by decide) (by decide)).elim, fun e => (ne e (by decide) (by decide)).elim,
      fun e => (ne e (by decide) (by decide)).elim, fun _ => ?_, fun e => (ne e (by decide) (by decide)).elim⟩
    show (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
    rw [fl]
    exact zs
  by_cases b3 : s.RIP = 0x4037b3
  · obtain ⟨_, rip⟩ := Cleanup.fork_zero_run inv active b3 step
    have zs : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := atS.signed b3
    rw [zs] at rip
    simp only [Bool.false_eq_true, ↓reduceIte] at rip
    apply ForkCtx.outside
    change u.RIP.toNat ∉ _
    rw [rip]
    decide
  by_cases out : u.RIP.toNat ∉ [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x404444]
  · exact ForkCtx.outside out
  have tg : u.RIP.toNat ∈ [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x404444] :=
    Decidable.of_not_not out
  rcases into_ret_at _ _ sweep_window (by decide +kernel) (by decide +kernel) bound aligned live inv
      active step selU tg with src | ⟨f, tail, cs, urip, ret⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at src
    rcases src with e | e | e
    · exact (aa (by apply BitVec.eq_of_toNat_eq; exact e)).elim
    · exact (ad (by apply BitVec.eq_of_toNat_eq; exact e)).elim
    · exact (b3 (by apply BitVec.eq_of_toNat_eq; exact e)).elim
  have mem : f ∈ callStack h := by rw [cs]; exact List.mem_cons_self
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin mem
  have cn := cont_toNat len
  obtain ⟨row, member, pcEq, lenEq⟩ := gateCallSite_of_length len
  have hit : row.pc.toNat + row.form.length ∈ [0x400216, 0x4037aa, 0x4037ad, 0x4037b3, 0x404444] := by
    rw [← pcEq, lenEq, ← cn, ← urip]
    exact tg
  obtain ⟨site, flen⟩ := cont_window row member hit
  have siteF : f.edge.before.RIP.toNat = 0x4037a5 := by rw [pcEq]; exact site
  have uRIP : u.RIP.toNat = 0x4037aa := by rw [urip, cn, siteF, ← lenEq, flen]
  obtain ⟨vis', _⟩ := wrapperFrame (b := (0x400214, Wrappers.pre400214)) (by decide) inv
    machines (by rw [cs]; rfl)
    (by rw [siteF]; decide +kernel) (by rw [siteF]; decide +kernel)
  have inside := (vis' _ (Control.activeContext active.1 active.2)).1
  change inWrapper _ s.RIP at inside
  have s216 : s.RIP = 0x400216 := by
    rcases inside with pre | iss | back
    · exact (not_ret _ (List.mem_append_left _ pre) ret.2.2).elim
    · exact (not_ret _ (List.mem_append_right _ (List.mem_singleton.mpr iss)) ret.2.2).elim
    · exact back.trans (by decide)
  have nz : s.regValue .rax ≠ 0 := by rw [← capture_get]; exact atS.ret s216
  have keep := ret_keeps m active ret step .rax (by decide)
  have ne {x : BitVec 64} (e : (ThreadContext.capture u).RIP = x) (d : x.toNat ≠ 0x4037aa) : False := by
    change u.RIP = x at e
    rw [e] at uRIP
    exact d uRIP
  refine ⟨fun e => (ne e (by decide)).elim, fun _ => ?_, fun e => (ne e (by decide)).elim,
    fun e => (ne e (by decide)).elim, fun e => (ne e (by decide)).elim⟩
  rw [capture_get, keep]
  exact nz

/-! ### On the source facts -/

/-- `ForkShown` at a state with source facts: the induction carries the source facts down to the
source of each edge (`Sub.Kept.src_prefix`). -/
theorem forkShown_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ForkShown h s := by
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s → ForkShown h s)
    (fun _ loaded _ => forkShown_boot loaded) ?_ inv).1 src
  intro h e held _ w source step next
  obtain ⟨s, d, u, es⟩ := e
  have now : SourceFacts h s := Sub.Kept.src_prefix next (tail := []) rfl
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    exact forkShown_run_at (Pid1Entries.switchAt_of_src now) (Pid1Entries.retAlignedAt_of_src now)
      now.extra.liveFrames now.prefixMachine source active step (held now)
  · exact forkShown_other_on now.machine now.prefixMachine source step
      (fun i eq sel => own ⟨i, eq, sel⟩) (held now)

/-- `parentSkipsChildArm_of` at a state with source facts (`ChildAssembly.ParentSkipsChildArmAt`). -/
theorem parentSkipsChildArm_src :
    ∀ {h s w}, Invariant installed h s w → SourceFacts h s → ¬ parentAt s 0x404444 := by
  rintro h s w inv src ⟨ctx, vis, ip⟩
  exact (forkShown_src inv src ctx vis).arm ip

end ProvableZdr.Gate.Proof.Sub.MTruncate
