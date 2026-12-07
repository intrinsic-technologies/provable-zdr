import ProvableZdr.Gate.Contracts.CallSetup.AgreementPath
import ProvableZdr.Gate.Contracts.CallSetup.MemcpyCopyInterval
import ProvableZdr.Gate.Contracts.CallSetup.PeerCopyArguments

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census
open ProvableZdr.Gate.Contracts.Wire

set_option maxRecDepth 32768 in
private theorem guardOnly :
    All.allEntries.all (fun row => row.1 == 0x401f19 || !(rowTargets row.1 row.2).contains 0x401f36) = true := by
  decide +kernel

/-- At the memcpy continuation, identify the actual LOAD caller and copy all
65 bytes from that caller's decoder result to the returned peer buffer. -/
theorem peerCopyReturn (cover : GateTransferCoverage) {h s w i u es} (frames : FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (sel : Control.selected s) (ret : Pid1Phase.RetSuccessor s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u 0x401f36) :
    ∃ pre call body v, h = pre ++ call :: body ∧ Invariant installed pre call.before v ∧
      Control.selected call.before ∧ call.before.RIP = 0x401f30 ∧ Control.selected u ∧
      u.regValue .rbx = call.before.regValue .rbx ∧
      ∀ j < 65, ∀ byte, Control.gateByte call.before (0x447bb8+j) = some byte →
        Control.gateByte u (0x447a50+j) = some byte := by
  obtain ⟨f,older,head,top,saved⟩ := frames (pre := h) (e := ⟨s,.run i,u,es⟩) (tail := []) rfl sel ret
  obtain ⟨pre,body,v,j,split,_,interval,prior,decision,active,_,caller,_⟩ :=
    ret_origin_of_slot inv sel ret.1 ret.2.1 ret.2.2 step arrived head saved top
  have pc : f.edge.before.RIP = 0x401f30 := BitVec.toNat_inj.mp
    (Option.some.inj (((by decide +kernel : previousStart (0x401f36 : BitVec 64).toNat = some 0x401f30).symm.trans caller).symm))
  have full : Invariant installed (pre ++ f.edge :: body) s w := split ▸ inv
  obtain ⟨ran,path⟩ := last_segment full.reached
  rw [decision] at ran
  have stack : f.edge.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl
      (by change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4; rw [pc]; decide)))
  obtain ⟨_,_,entry,_,_,regs,ext,_⟩ := Receive.load_memcpy_got_call (disp := 0x53b2) (.inl ⟨rfl,rfl⟩)
    prior.endpoint.refined.machine active pc stack ran
  have tables : KernelTables f.edge.before f.edge.after := by unfold KernelTables; rw [ext]
  have solo := (dispatcher_solo prior.endpoint active (by rw [pc]; decide)).of_tables tables
  obtain ⟨kept,op,ip⟩ := memcpyFrameInterval (pre := pre ++ [f.edge]) solo entry interval path
    (by simpa [List.append_assoc] using full)
  have atRet : s.RIP = 0x40681e := by
    have opcode := ret.2.2
    rw [ip] at opcode
    cases op with
    | ret => exact ip
    | plain p =>
      exact False.elim ((show ∀ q : MemcpyPlain,
        Qemu.image.byte (0x23000 + ((Memcpy.Instruction.plain q).pc.toNat - 0x400000)) ≠ 0xc3
        from by intro q; cases q <;> decide +kernel) p opcode)
    | moves p =>
      exact False.elim ((show ∀ q : MemcpyPart,
        Qemu.image.byte (0x23000 + ((Memcpy.Instruction.moves q).pc.toNat - 0x400000)) ≠ 0xc3
        from by intro q; cases q <;> decide +kernel) p opcode)
  obtain ⟨_,activeU,_,_,returned,back,_⟩ := Receive.memcpy_ret_step inv.endpoint.refined.machine sel atRet step
  have pushed : f.edge.after.regValue .rbx = f.edge.before.regValue .rbx := regs 3 (by decide)
  have bx : u.regValue .rbx = s.regValue .rbx := back 3 (by decide)
  refine ⟨pre,f.edge,body,v,split,prior,active,pc,activeU,bx.trans (kept.trans pushed),?_⟩
  obtain ⟨si,di,dx⟩ := peerCopyArguments cover prior active pc
  have src : f.edge.after.regValue .rsi = 0x447bb8 := (regs 6 (by decide)).trans si
  have dst : f.edge.after.regValue .rdi = 0x447a50 := (regs 7 (by decide)).trans di
  have n : f.edge.after.regValue .rdx = 65 := (regs 2 (by decide)).trans dx
  have copied := loadMemcpyCopyAtRet (pre := pre ++ [f.edge]) (src := 0x447bb8) (dst := 0x447a50)
    (by decide) solo entry src dst n interval path (by simpa [List.append_assoc] using full) atRet
  intro j bound byte source
  have unchanged : Control.gateByte f.edge.after (0x447bb8+j) = Control.gateByte f.edge.before (0x447bb8+j) := by
    apply Receive.gateByte_applyByteStores_outside prior.endpoint.refined.machine active ext
    intro q hq hit
    have checked : (writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), (0x401f30 : BitVec 64) + 6⟩).all
        (fun v => decide (v.1 < 0x447bb8)) = true := by decide +kernel
    have low := of_decide_eq_true (List.all_eq_true.mp checked q hq)
    omega
  have result := copied j bound byte (unchanged.trans source)
  simpa only [Control.gateByte,returned] using result

private theorem copyReturnBase (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (base : Receive.LoadSession) (sb : SwitchBounds)
    (handlers : Pid1HandlerPremises) {h s w i u es} (frames : FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (sel : Control.selected s) (ret : Pid1Phase.RetSuccessor s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u 0x401f36) :
    Control.selected u ∧ u.regValue .rbx = 0x44e040 := by
  obtain ⟨pre,call,tail,v,split,prior,active,pc,selU,bx,_⟩ := peerCopyReturn cover frames inv sel ret step arrived
  have earlier : FramesAt (pre ++ call :: tail) := split ▸ (show FramesAt h from frames.prefix)
  exact ⟨selU,bx.trans (decodeGuardBase rmi cover base sb handlers
    (@FramesAt.prefix pre (call :: tail) earlier) prior active (.inr pc))⟩

theorem peerJoinSource (sb : SwitchBounds) {hist src w i u es v}
    (prior : Invariant installed hist src w) (selected : Control.selected src)
    (run : Engine.step P src (.run i) = .next u es)
    (full : Invariant installed (hist ++ [⟨src,.run i,u,es⟩]) u v) (arrived : parentAt u 0x401f36) :
    src.RIP = 0x401f19 ∨ Pid1Phase.RetSuccessor src := by
  rcases prior.endpoint.refined.machine.control selected with gate | live
  · rcases gateSource_or_return sb (src := 0x401f19) prior gate selected run arrived (fun row mem hit => by
      have yes := List.all_eq_true.mp guardOnly row mem
      exact (Bool.or_eq_true_iff.mp yes).elim (fun eq => beq_iff_eq.mp eq)
        (fun no => False.elim (by simp at no; exact no hit))) with branch | ⟨ret,_⟩
    · exact Or.inl branch
    · exact Or.inr ret
  · obtain ⟨ctx,seen,pos⟩ := arrived
    have activeU := (LiveCryptoDF.liveCrypto_step_stack prior live selected run).2.2.1
    obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext activeU.1 activeU.2))
    change u.RIP = 0x401f36 at pos
    obtain ⟨_,e,_,_,ret,_,_,_,call,retPC,_,_⟩ :=
      cryptoReturnHistory live selected.1 run full (by rw [pos]; decide) (by rw [pos]; decide)
    have checked : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x401f36) = true := by decide +kernel
    have absent : ret ≠ 0x401f36 := by simpa using List.all_eq_true.mp checked _ call.call
    exact (absent (retPC.symm.trans (congrArg BitVec.toNat pos))).elim

/-- The LOAD scalar pointer store reads the session base after the decoder's optional
65-byte copy and the zeroing of the decoder output. -/
theorem agreementSession_at (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (base : Receive.LoadSession) (sb : SwitchBounds)
    (handlers : Pid1HandlerPremises) {h s w} (frames : FramesAt h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x402187) : s.regValue .rbx = 0x44e040 := by
  apply agreementBase_of_clearEntry cover _ frames inv sel pc
  intro h t w earlier v active joined
  apply visibleAt_of_runs (target := 0x401f36) (fun ctx => ctx.get .rbx = 0x44e040) rmi handlers
    (by decide) _ _ earlier v _ (Control.activeContext active.1 active.2) joined
  · intro z mem
    have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x401f36) = true := by decide +kernel
    simpa using List.all_eq_true.mp checked z mem
  · intro hist src w i u es c fsrc prior selected run full ctx seen pos
    have arrived : parentAt u 0x401f36 := ⟨ctx,seen,pos⟩
    rcases peerJoinSource sb prior selected run full arrived with branch | ret
    · obtain ⟨ext,regs,_⟩ := (JumpForm.jcc8 4 0x1b).step prior.endpoint.refined.machine selected
        (by rw [branch]; decide) (by rw [branch]; decide) (by rw [branch]; decide +kernel) run
      have activeU : Control.selected u := by simpa only [Control.selected,ext] using selected
      obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext activeU.1 activeU.2))
      have bx : u.regValue .rbx = src.regValue .rbx := by simp [State.regValue,regs]
      exact bx.trans (decodeGuardBase rmi cover base sb handlers fsrc.prefix prior selected (.inl branch))
    · obtain ⟨selU,bx⟩ := copyReturnBase rmi cover base sb handlers fsrc prior selected ret run arrived
      obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext selU.1 selU.2))
      exact bx


theorem peerCopyReturn_on {h s w i u es} (transfers : PriorTransfers h) (frames : FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (sel : Control.selected s) (ret : Pid1Phase.RetSuccessor s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u 0x401f36) :
    ∃ pre call body v, h = pre ++ call :: body ∧ Invariant installed pre call.before v ∧
      Control.selected call.before ∧ call.before.RIP = 0x401f30 ∧ Control.selected u ∧
      u.regValue .rbx = call.before.regValue .rbx ∧
      ∀ j < 65, ∀ byte, Control.gateByte call.before (0x447bb8+j) = some byte →
        Control.gateByte u (0x447a50+j) = some byte := by
  obtain ⟨f,older,head,top,saved⟩ := frames (pre := h) (e := ⟨s,.run i,u,es⟩) (tail := []) rfl sel ret
  obtain ⟨pre,body,v,j,split,_,interval,prior,decision,active,_,caller,_⟩ :=
    ret_origin_of_slot inv sel ret.1 ret.2.1 ret.2.2 step arrived head saved top
  have pc : f.edge.before.RIP = 0x401f30 := BitVec.toNat_inj.mp
    (Option.some.inj (((by decide +kernel : previousStart (0x401f36 : BitVec 64).toNat = some 0x401f30).symm.trans caller).symm))
  have full : Invariant installed (pre ++ f.edge :: body) s w := split ▸ inv
  obtain ⟨ran,path⟩ := last_segment full.reached
  rw [decision] at ran
  have stack : f.edge.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl
      (by change 0x4011b1 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat ≤ 0x4057e4; rw [pc]; decide)))
  obtain ⟨_,_,entry,_,_,regs,ext,_⟩ := Receive.load_memcpy_got_call (disp := 0x53b2) (.inl ⟨rfl,rfl⟩)
    prior.endpoint.refined.machine active pc stack ran
  have tables : KernelTables f.edge.before f.edge.after := by unfold KernelTables; rw [ext]
  have solo := (dispatcher_solo prior.endpoint active (by rw [pc]; decide)).of_tables tables
  obtain ⟨kept,op,ip⟩ := memcpyFrameInterval (pre := pre ++ [f.edge]) solo entry interval path
    (by simpa [List.append_assoc] using full)
  have atRet : s.RIP = 0x40681e := by
    have opcode := ret.2.2
    rw [ip] at opcode
    cases op with
    | ret => exact ip
    | plain p =>
      exact False.elim ((show ∀ q : MemcpyPlain,
        Qemu.image.byte (0x23000 + ((Memcpy.Instruction.plain q).pc.toNat - 0x400000)) ≠ 0xc3
        from by intro q; cases q <;> decide +kernel) p opcode)
    | moves p =>
      exact False.elim ((show ∀ q : MemcpyPart,
        Qemu.image.byte (0x23000 + ((Memcpy.Instruction.moves q).pc.toNat - 0x400000)) ≠ 0xc3
        from by intro q; cases q <;> decide +kernel) p opcode)
  obtain ⟨_,activeU,_,_,returned,back,_⟩ := Receive.memcpy_ret_step inv.endpoint.refined.machine sel atRet step
  have pushed : f.edge.after.regValue .rbx = f.edge.before.regValue .rbx := regs 3 (by decide)
  have bx : u.regValue .rbx = s.regValue .rbx := back 3 (by decide)
  refine ⟨pre,f.edge,body,v,split,prior,active,pc,activeU,bx.trans (kept.trans pushed),?_⟩
  obtain ⟨si,di,dx⟩ := peerCopyArguments_on (PriorTransfers.prefix (b := f.edge :: body) (split ▸ transfers)) prior active pc
  have src : f.edge.after.regValue .rsi = 0x447bb8 := (regs 6 (by decide)).trans si
  have dst : f.edge.after.regValue .rdi = 0x447a50 := (regs 7 (by decide)).trans di
  have n : f.edge.after.regValue .rdx = 65 := (regs 2 (by decide)).trans dx
  have copied := loadMemcpyCopyAtRet (pre := pre ++ [f.edge]) (src := 0x447bb8) (dst := 0x447a50)
    (by decide) solo entry src dst n interval path (by simpa [List.append_assoc] using full) atRet
  intro j bound byte source
  have unchanged : Control.gateByte f.edge.after (0x447bb8+j) = Control.gateByte f.edge.before (0x447bb8+j) := by
    apply Receive.gateByte_applyByteStores_outside prior.endpoint.refined.machine active ext
    intro q hq hit
    have checked : (writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), (0x401f30 : BitVec 64) + 6⟩).all
        (fun v => decide (v.1 < 0x447bb8)) = true := by decide +kernel
    have low := of_decide_eq_true (List.all_eq_true.mp checked q hq)
    omega
  have result := copied j bound byte (unchanged.trans source)
  simpa only [Control.gateByte,returned] using result

private theorem copyReturnBase_when {Q : List Edge → Prop} (L : LateFacts Q) (base : SessionWhen Q)
    (handlers : Pid1HandlerPremises) {h s w i u es} (q : Q h) (frames : FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (sel : Control.selected s) (ret : Pid1Phase.RetSuccessor s)
    (step : Engine.step P s (.run i) = .next u es) (arrived : parentAt u 0x401f36) :
    Control.selected u ∧ u.regValue .rbx = 0x44e040 := by
  obtain ⟨pre,call,tail,v,split,prior,active,pc,selU,bx,_⟩ := peerCopyReturn_on (L.past q).transfers frames inv sel ret step arrived
  have earlier : FramesAt (pre ++ call :: tail) := split ▸ (show FramesAt h from frames.prefix)
  exact ⟨selU,bx.trans (decodeGuardBase_when L base handlers (L.cut q split)
    (@FramesAt.prefix pre (call :: tail) earlier) prior active (.inr pc))⟩

theorem peerJoinSource_at {hist src w i u es v}
    (prior : Invariant installed hist src w) (selected : Control.selected src)
    (bound : ∀ j : GateJumpTable, src.RIP = j.pc → (j.index src).toNat < j.count)
    (run : Engine.step P src (.run i) = .next u es)
    (full : Invariant installed (hist ++ [⟨src,.run i,u,es⟩]) u v) (arrived : parentAt u 0x401f36) :
    src.RIP = 0x401f19 ∨ Pid1Phase.RetSuccessor src := by
  rcases prior.endpoint.refined.machine.control selected with gate | live
  · rcases gateSource_or_return_at (src := 0x401f19) bound prior gate selected run arrived (fun row mem hit => by
      have yes := List.all_eq_true.mp guardOnly row mem
      exact (Bool.or_eq_true_iff.mp yes).elim (fun eq => beq_iff_eq.mp eq)
        (fun no => False.elim (by simp at no; exact no hit))) with branch | ⟨ret,_⟩
    · exact Or.inl branch
    · exact Or.inr ret
  · obtain ⟨ctx,seen,pos⟩ := arrived
    have activeU := (LiveCryptoDF.liveCrypto_step_stack prior live selected run).2.2.1
    obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext activeU.1 activeU.2))
    change u.RIP = 0x401f36 at pos
    obtain ⟨_,e,_,_,ret,_,_,_,call,retPC,_,_⟩ :=
      cryptoReturnHistory live selected.1 run full (by rw [pos]; decide) (by rw [pos]; decide)
    have checked : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x401f36) = true := by decide +kernel
    have absent : ret ≠ 0x401f36 := by simpa using List.all_eq_true.mp checked _ call.call
    exact (absent (retPC.symm.trans (congrArg BitVec.toNat pos))).elim

theorem agreementSession_at_when {Q : List Edge → Prop} (L : LateFacts Q) (base : SessionWhen Q)
    (handlers : Pid1HandlerPremises) {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x402187) : s.regValue .rbx = 0x44e040 := by
  apply agreementBase_of_clearEntry_when L _ q frames inv sel pc
  intro h t w qe earlier v active joined
  apply visibleHistory_of_runs_when (target := 0x401f36) (fun _ _ ctx => ctx.get .rbx = 0x44e040) L handlers
    (by decide) _ (fun _ _ _ _ old => old) _ qe earlier v _ (Control.activeContext active.1 active.2) joined
  · intro z mem
    have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != 0x401f36) = true := by decide +kernel
    simpa using List.all_eq_true.mp checked z mem
  · intro hist src w i u es c qs fsrc prior selected run full ctx seen pos
    have arrived : parentAt u 0x401f36 := ⟨ctx,seen,pos⟩
    rcases peerJoinSource_at prior selected (L.bound (L.trunc qs) prior selected) run full arrived with branch | ret
    · obtain ⟨ext,regs,_⟩ := (JumpForm.jcc8 4 0x1b).step prior.endpoint.refined.machine selected
        (by rw [branch]; decide) (by rw [branch]; decide) (by rw [branch]; decide +kernel) run
      have activeU : Control.selected u := by simpa only [Control.selected,ext] using selected
      obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext activeU.1 activeU.2))
      have bx : u.regValue .rbx = src.regValue .rbx := by simp [State.regValue,regs]
      exact bx.trans (decodeGuardBase_when L base handlers (L.trunc qs) fsrc.prefix prior selected (.inl branch))
    · obtain ⟨selU,bx⟩ := copyReturnBase_when L base handlers (L.trunc qs) fsrc prior selected ret run arrived
      obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext selU.1 selU.2))
      exact bx

end ProvableZdr.Gate.Proof.CallSetup
