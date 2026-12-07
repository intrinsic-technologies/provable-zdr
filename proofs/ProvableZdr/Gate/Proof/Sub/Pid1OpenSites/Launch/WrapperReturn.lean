import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface

/-! # Machine control after a launch call

`wrapper_return` generalises `Receive.wrapper_ret_machine` in three ways:

* from three `ret` PCs to the eight launch wrappers (`wrapperRets`);
* to edges after which PID 1 is parked at a wrapper's `ret` or still inside its call
  (`ParentAfter`); the scrub context of a saved call is `none`;
* from "every gate byte kept" to the two facts the scrub progress uses: the edge starts with no
  scrub context (a reply or a resume of a saved call), and the terminal scrub range stays filled
  once a pause was seen. A copy-out (`wait4`'s status word, a pipe `read`) only has to miss that
  range under a pause.

The backing-page fact is taken directly (`Control.PrivateBacking`), since a fork adds the child's
space and a copy-out may grow the stack. `wrapper_return_of_frame` derives it from equal spaces
and a monotone page counter, for calls that copy nothing out. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86Proofs X86.UserProcess CallSetup

private theorem writes_not_mem {cs : List Component} (check : cs.all (fun c => !c.isMem) = true)
    (c : Component) (mem : c ∈ cs) : c.isMem = false := by
  simpa using List.all_eq_true.mp check c mem

set_option hygiene false in
local macro "ret_instr " fn:ident "," place:ident "," idx:num "," body:ident "," code:ident "," pc:num : tactic =>
  `(tactic|
    (refine ⟨⟨⟨⟨$fn, $place⟩, 2, $idx, $body $place⟩, by rw [atPC]; kernel_rfl, ?_⟩,
        fun _ => mid.of_inputs, ?_⟩
     · intro t view j
       obtain ⟨rip, pre⟩ := mkPre t view j
       rw [rip]
       simp [$body:ident, Control.guards, show ($place).pc $code $idx = ($pc : BitVec 64) from rfl]
       exact ⟨pre, writesOk_noMem (writes_not_mem (by kernel_rfl))⟩
     · intro repeated; rw [next.ready.repeatClear] at repeated; contradiction))

/-- `Control.GateInstruction` at the `ret` of each launch wrapper. -/
theorem launch_ret_instruction {s : KernelState} {tsc pfp}
    (pc : s.RIP.toNat ∈ wrapperRets)
    (next : ReadyToStepAt tsc pfp s) (read : Readable s.external (stackPtr s) 8)
    (low : (stackTop s).toNat < LinuxUserProofs.Memory.userLimit) : Control.GateInstruction s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pfp)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pfp
  have mid : ReadyMidRepAt tsc pfp s := next.midRep
  have mkPre : ∀ (t : KernelState)
      (same : Control.GuardFrame t s)
      (j : StepInputs), t.RIP = s.RIP ∧ ForAllInputs (DataRetPre s.RIP) (attemptState t j.bits) := by
    intro t same j
    have rip : t.RIP = s.RIP := same.rip
    have access : Readable t.external (stackPtr t) 8 := by
      rw [same.stackPtr]; exact (same.readable _ _).mpr read
    have word : stackTop t = stackTop s := same.stackTop
    exact ⟨rip, (forAllInputs_dataRetPre (s := attemptState t j.bits) rip).mpr
      ⟨access, by change (stackTop t).toNat < _; rw [word]; exact low⟩⟩
  have toBv (n : Nat) (hn : s.RIP.toNat = n) : s.RIP = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by
      have hlt : n < 2^64 := hn ▸ s.RIP.isLt
      rw [hn]; exact (Nat.mod_eq_of_lt hlt).symm)
  simp only [wrapperRets, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with h | h | h | h | h | h | h | h
  · have atPC : s.RIP = 0x4000d0 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_4000c0.fn, Img.place_f_4000c0, 5, Img.Fn.f_4000c0.b2, Img.Fn.f_4000c0.code, 0x4000d0
  · have atPC : s.RIP = 0x400117 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400100.fn, Img.place_f_400100, 7, Img.Fn.f_400100.b2, Img.Fn.f_400100.code, 0x400117
  · have atPC : s.RIP = 0x400170 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400160.fn, Img.place_f_400160, 5, Img.Fn.f_400160.b2, Img.Fn.f_400160.code, 0x400170
  · have atPC : s.RIP = 0x400216 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400200.fn, Img.place_f_400200, 8, Img.Fn.f_400200.b2, Img.Fn.f_400200.code, 0x400216
  · have atPC : s.RIP = 0x400234 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400220.fn, Img.place_f_400220, 7, Img.Fn.f_400220.b2, Img.Fn.f_400220.code, 0x400234
  · have atPC : s.RIP = 0x400272 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400260.fn, Img.place_f_400260, 6, Img.Fn.f_400260.b2, Img.Fn.f_400260.code, 0x400272
  · have atPC : s.RIP = 0x400297 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400280.fn, Img.place_f_400280, 7, Img.Fn.f_400280.b2, Img.Fn.f_400280.code, 0x400297
  · have atPC : s.RIP = 0x40034b := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400330.fn, Img.place_f_400330, 8, Img.Fn.f_400330.b2, Img.Fn.f_400330.code, 0x40034b

private theorem rets_facts : wrapperRets.all (fun n =>
    n ∉ ReleasePC.stos && n ∉ ReleasePC.pauseLoop && n != 0x4000a7 && decide (n < 0x4011b1) &&
    decide (0x400000 ≤ n) && decide (n < 0x407000) &&
    decide (Qemu.image.byte (0x23000 + (n - 0x400000)) = 0xc3)) = true := by decide +kernel

private theorem ret_fact {n : Nat} (mem : n ∈ wrapperRets) :
    n ∉ ReleasePC.stos ∧ n ∉ ReleasePC.pauseLoop ∧ n ≠ 0x4000a7 ∧ n < 0x4011b1 ∧
      0x400000 ≤ n ∧ n < 0x407000 ∧ Qemu.image.byte (0x23000 + (n - 0x400000)) = 0xc3 := by
  have := List.all_eq_true.mp rets_facts n mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := this
  exact ⟨a, b, c, d, e, f, g⟩

/-- Every scrub context after the edge is at a wrapper's `ret`. -/
private theorem context_at_ret {e : Edge} (after : ParentAfter e) {ctx : Machine.ThreadContext}
    (live : Control.scrubContext e.after = some ctx) : ctx.RIP.toNat ∈ wrapperRets := by
  unfold Control.scrubContext at live
  cases found : e.after.external.task? pid1 with
  | none => simp [found, bind, Option.bind] at live
  | some t =>
    simp only [found, bind, Option.bind] at live
    cases ph : t.phase with
    | user =>
      rw [ph] at live
      cases cur : e.after.external.current with
      | none => simp [cur, guard, failure, Alternative.failure] at live
      | some tid =>
        by_cases same : tid = pid1
        · subst same
          simp [cur, guard, pure] at live
          subst live
          exact after.user ⟨cur, by rw [found]; simp [ph, Task.Phase.isUser]⟩
        · simp [cur, same, guard, failure, Alternative.failure] at live
    | parked c =>
      rw [ph] at live
      obtain rfl := Option.some.inj live
      exact after.parked t _ found ph
    | _ => rw [ph] at live; cases live

/-- `Successor.dispatcher_main` for any state whose scrub contexts all sit below the dispatcher. -/
theorem dispatcher_low {u : KernelState}
    (low : ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP.toNat < 0x4011b1) :
    Control.DispatcherFrame u := by
  constructor
  · intro ctx found range
    have := low ctx found
    omega
  · intro ctx found range
    have := low ctx found
    rcases range with range | range
    · omega
    · rw [range] at this; contradiction
  · intro ctx found target ret atPC
    have minPC : ∀ row ∈ ReleasePC.cryptoCalls, 0x4011b1 ≤ row.1 := by decide +kernel
    exact (Nat.not_le_of_gt (low ctx found) (minPC _ atPC)).elim
  all_goals
    intro ctx found pc
    have small := low ctx found
    rw [pc] at small
    contradiction

/-- The machine control after a reply to PID 1 or a resume of PID 1 at the launch site. -/
theorem wrapper_return {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (mi' : MachineInv e.after) (after : ParentAfter e)
    (context : Control.scrubContext e.before = none)
    (setup : Control.selected e.after → VM.SyscallSetup e.after ∧ ReadyToStepAt 0 true e.after)
    (images : Control.ImageLayout (h ++ [e]) e.after)
    (backing : Control.PrivateBacking e.after)
    (terminal : (Control.AtPause e.before ∨ ∃ z ∈ h, Control.AtPause z.before) →
      Control.filled e.after ByteScrub.terminal.dst.toNat
        (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0)
    (priv : Control.PrivateWrites e.after.external) :
    Control.MachineControl (h ++ [e]) e.after := by
  have m := inv.endpoint.refined.machine
  have scrub : Control.ScrubProgress (h ++ [e]) e.after := by
    constructor
    · intro ctx live site
      exact ((ret_fact (context_at_ret after live)).1 site).elim
    · intro pre edge tail split peer ctx live site a n v progress
      rcases List.eq_nil_or_concat tail with rfl | ⟨prior, last, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
        rw [context] at live; cases live
      · have eqn : h ++ [e] = (pre ++ edge :: prior) ++ [last] := by
          simpa only [List.concat_eq_append, List.append_assoc, List.cons_append] using split
        exact m.scrub.peer pre edge prior (List.append_singleton_inj.mp eqn).1 peer ctx live
          site a n v progress
    · intro paused
      rcases paused with ⟨ctx, live, cut⟩ | ⟨z, member, pause⟩
      · exact ((ret_fact (context_at_ret after live)).2.1 cut).elim
      · rcases List.mem_append.mp member with past | last
        · exact terminal (.inr ⟨z, past, pause⟩)
        · obtain rfl := List.mem_singleton.mp last
          exact terminal (.inl pause)
    · rintro (⟨ctx, live, rep | loop⟩ | ⟨t, ent, lookup, phase, nr⟩)
      · change ctx.RIP = 0x4000a7 at rep
        exact ((ret_fact (context_at_ret after live)).2.2.1 (by rw [rep]; rfl)).elim
      · exact ((ret_fact (context_at_ret after live)).2.1 loop).elim
      · have saved := after.saved t ent lookup (by
          rcases phase with ph | ph
          · exact .inl ph
          · exact .inr ⟨_, ph⟩)
        rw [nr] at saved
        exact absurd saved (by decide)
  have dispatcher : Control.DispatcherFrame e.after :=
    dispatcher_low (fun _ live => (ret_fact (context_at_ret after live)).2.2.2.1)
  exact Successor.machine_of_layout images scrub dispatcher priv backing (fun active => (setup active).1)
    (fun active => by
      obtain ⟨_, ready⟩ := setup active
      have atRet := after.user active
      obtain ⟨_, _, _, _, lo, hi, opcode⟩ := ret_fact atRet
      obtain ⟨read, low⟩ := Receive.ret_stack_ready mi' active lo hi opcode
      exact .inl (launch_ret_instruction atRet ready read low))

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
