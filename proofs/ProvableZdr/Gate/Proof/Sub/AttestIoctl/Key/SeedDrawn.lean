import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedStatements
import ProvableZdr.Gate.Contracts.CallSetup.ScalarClear
import ProvableZdr.Gate.Contracts.CallSetup.ScalarCopyRegister
import ProvableZdr.Gate.Contracts.CallSetup.SwitchBoundsMachine
import ProvableZdr.Gate.Contracts.CallSetup.PublicPointer
import ProvableZdr.Gate.Contracts.CallSetup.ScalarSource
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers
import ProvableZdr.Gate.Contracts.CallSetup.PeerContinuation
import ProvableZdr.Gate.Contracts.CallSetup.Arguments
import ProvableZdr.Gate.Contracts.CallSetup.FramesAt
import ProvableZdr.Gate.Contracts.Receive.AttestScalarReturn
import ProvableZdr.Gate.Contracts.Receive.LoadOps
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Pid1Prov.Step
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Table

/-! # `SeedDrawn` and `DescriptorAt`: the public-key CALL `0x40191a`

`SeedDrawn`: at the public-key CALL the observed seed `[0x447a50, 0x447a70)` is a drawn seed with
a public key.
* `firstPublicScalar'` (a copy of the main proof's `Crypto.LateCalls.firstPublicScalar`, with the frame and
  transfer facts as parameters): `CopiedScalar h p 0x447a50`, i.e. the scalar validator CALL
  `0x401547` before `p` returned with success at `first`, and `[0x447a50, +32)` at `p` holds every
  32 bytes the validator's output `rcx+8` held at `first`;
* `attest_scalar_from_wrapper` on that CALL edge: a seed of the received draws whose decoding is
  the success; on success the output `0x447bb8` holds it;
* the CALL's `rcx = 0x447bb0` (`DispatcherFrame.secret`), so the seed is at `0x447a50` at `p`, and
  `CopiedScalar.accepted` gives its public key.

`DescriptorAt`: the pointer word `[0x447aa0, +8)` holds `0x447a50` (the main proof's
`first_public_pointer`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser CallSetup

/-! ### Suppliers, with the existing-sorry facts as parameters -/

/-- The PID-1 handler premises (as `Crypto.LateCalls.handlers`, private). -/
theorem handlers' : Census.Pid1HandlerPremises :=
  ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept,
   Pid1Phase.start_kept, Pid1Phase.resume_kept⟩

/-- Copy of `Crypto.LateCalls.drawReturnR13`: `r13 = 0x447bb8` at the draw return `0x401458`, from
the carried PID-1 table. -/
theorem drawReturnR13' {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401458) : s.regValue .r13 = 0x447bb8 :=
  Pid1Prov.drawReturnR13_of_table
    (inv.extra.pid1Frames.2.2.2.2.1 sel (Sub.Pid1Stack.row_of_reached (by
      change ReleasePC.reached s.RIP.toNat = true; rw [pc]; decide +kernel))) pc

private noncomputable def firstSetup := callBlocks[4]'(by decide +kernel)

open CryptoBridge Receive in
set_option maxRecDepth 8192 in
/-- Copy of `Crypto.LateCalls.setupKeepsScalar` (private). -/
private theorem setupKeepsScalar (j : Fin firstSetup.steps) {h s i u es}
    (m : Control.MachineControl h s) (sel : Control.selected s) (ip : s.RIP = firstSetup.pc j.val)
    (run : Engine.step P s (.run i) = .next u es) : KernelTables s u ∧
    ∀ n < 32, Control.gateByte u (0x447a50+n) = Control.gateByte s (0x447a50+n) := by
  let stores := localStores01.filter fun row => decide (row.offset + row.width ≤ 0x80 ∨ 0xa0 ≤ row.offset)
  have rows : ∀ k : Fin firstSetup.steps, (firstSetup.pc k.val).toNat ∈ stores.map DispatcherStore.pc ∨
      (firstSetup.pc k.val).toNat ∈ abiRegisterMoves.map RegisterMove.pc ∨ firstSetup.pc k.val = 0x401858 := by
    decide +kernel
  rcases rows j with store | move | lea
  · obtain ⟨row,mem,eq⟩ := List.mem_map.mp store
    obtain ⟨listed,apart⟩ := List.mem_filter.mp mem
    apply Receive.store_keeps_window (lo := 0x80) (len := 32) m sel row
      ((congrArg BitVec.toNat ip).trans eq.symm) _ (of_decide_eq_true apart) run
    exact List.mem_map_of_mem (by simp [dispatcherLocalStores,listed])
  · obtain ⟨row,mem,eq⟩ := List.mem_map.mp move
    have ext := (Receive.move_keeps m sel row mem ((congrArg BitVec.toNat ip).trans eq.symm) run).2.1
    exact ⟨by unfold KernelTables; rw [ext],fun _ _ => by simp only [Control.gateByte,ext]⟩
  · obtain ⟨_,_,_,_,ext⟩ := LoadOp.step m sel 0x401858 (.leaR64 0x48 0 (.sib 4 none 0 (.d32 0x80)))
      (by decide +kernel) (ip.trans lea) trivial run
    change u.external = s.external at ext
    exact ⟨by unfold KernelTables; rw [ext],fun _ _ => by simp only [Control.gateByte,ext]⟩

/-- Copy of `Crypto.LateCalls.firstScalarAtSetup` (private), with parameters. -/
theorem firstScalarAtSetup' (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (coverage : GateTransferCoverage)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4017f0) :
    CopiedScalar h s 0x447a50 := by
  have switch : Census.SwitchBounds :=
    switchBounds_of_machine_frames reached_machineInv coverage handlers'
  apply scalarAtPublicSetupOfClear reached_machineInv coverage switch _ inv sel pc
  intro hist t c prior active ip
  exact scalarClearEntry reached_machineInv coverage switch handlers'
    (scalarCopyR13_of_drawReturn reached_machineInv coverage switch handlers' drawReturnR13'
      (fun inv => FramesAt.of_own liveFrames retAligned inv))
    (FramesAt.of_own liveFrames retAligned prior) prior active ip

/-- Copy of `Crypto.LateCalls.firstPublicScalar`, with parameters: at the public-key CALL the
scalar at `0x447a50` is a copy of a successful validator output. -/
theorem firstPublicScalar' (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (coverage : GateTransferCoverage)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40191a) : CopiedScalar h s 0x447a50 := by
  refine (historyField_of_path_steps_when (b := firstSetup.path) (fun _ => True) (fun _ => trivial)
    (fun _ => crypto_caller_of_transfers (b := firstSetup) (List.getElem_mem ..) coverage)
    0 (fun _ hist t => CopiedScalar hist t 0x447a50) (by decide +kernel)
    (fun e view ok => ValidatorSite.Copied.quiet (k := .scalar) ok [e] view) ?_
    trivial inv (k := firstSetup.steps) (by decide +kernel) (Nat.le_refl _)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t c i u es v _ prior active ip prev run after _
  obtain ⟨tables,keep⟩ := setupKeepsScalar j prior.endpoint.refined.machine active ip run
  have source : CopiedScalar hist t 0x447a50 := by
    by_cases start : j.val = 0
    · rw [start] at ip
      exact firstScalarAtSetup' retAligned liveFrames coverage prior active ip
    · exact prev (by omega)
  have activeU : Control.selected u := by unfold Control.selected; rw [tables]; exact active
  refine ⟨tables,ValidatorSite.Copied.append (k := .scalar) source [_] ?_⟩
  intro b size bytes
  apply Receive.bytesAt_of_gateBytes after.endpoint.refined.machine activeU
  intro n
  change b.size = 32 at size
  rw [keep n.val (size ▸ n.isLt)]
  exact Receive.gateByte_of_bytesAt bytes n.val n.isLt

/-! ### `SeedDrawn` -/

/-- The received draws only grow along the history. -/
theorem draws_append {a b : List Edge} {x : ByteArray} (mem : x ∈ (rxAt installed a).draws) :
    x ∈ (rxAt installed (a ++ b)).draws := by
  have eq : ∀ es : List Edge, (rxAt installed es).draws = es.filterMap (fun e : Edge => do
      let c ← e.call
      guard (c.tid == pid1 && c.nr == 318)
      returnedBytes e c c.args.arg1) := fun _ => rfl
  rw [eq] at mem ⊢
  rw [List.filterMap_append]
  exact List.mem_append_left _ mem

/-- **`SeedDrawn`.** -/
theorem seedDrawn (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (coverage : GateTransferCoverage)
    (origin : Receive.AttestReturnOrigin) (scalar : Crypto.AtCall Crypto.secretOp)
    (cert : ImageCertificate .p256) : SeedDrawn := by
  intro h p w inv sel pc
  have cut := firstPublicScalar' retAligned liveFrames coverage inv sel pc
  obtain ⟨sk, valid, skSize, skBytes⟩ := cut.accepted scalar cert inv
  obtain ⟨pre, call, body, first, tail, split, site, issued, entry, inside, returned, ok, copy⟩ := cut
  subst split
  obtain ⟨cursor, atReturn⟩ := inv.prefix (pre ++ call :: body).length first (by simp)
  have prior : Invariant installed (pre ++ call :: body) first.before cursor := by
    simpa only [List.take_left] using atReturn
  obtain ⟨old, atCall⟩ := prior.prefix pre.length call (by simp)
  have before : Invariant installed pre call.before old := by simpa using atCall
  have active : Control.selected call.before := CallSetup.active issued
  have pcC : call.before.RIP = 0x401547 := site
  obtain ⟨seed, size, seen, dec⟩ :=
    Receive.attest_scalar_from_wrapper coverage origin prior active issued pcC inside returned cert
      scalar
  have rcxC : reg call.before .rcx = 0x447bb0 :=
    (before.endpoint.refined.machine.dispatcher.secret _
      (Control.activeContext active.1 active.2) pcC).output
  have rcxA : reg call.after .rcx = 0x447bb0 :=
    ((call_push before.endpoint.refined.machine issued).registers .rcx (by decide)).trans rcxC
  split at dec
  · exact absurd ok dec
  · obtain ⟨_, _, sb⟩ := dec
    have atP : bytesAt p 0x447a50 seed := copy seed size (by rw [rcxA]; exact sb)
    have same : sk = seed := bytesAt_unique (skSize.trans size.symm) skBytes atP
    subst same
    obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp valid
    exact ⟨sk, pk, size, draws_append seen, hpk, atP⟩

/-! ### `DescriptorAt` -/

/-- At the public-key CALL the descriptor word `[0x447aa0, +8)` points at the seed `0x447a50`
(stored by `mov [rsp+0xd0],rax` at `0x401860`). -/
def DescriptorAt : Prop :=
  ∀ {h p w}, Invariant installed h p w → Control.selected p → p.RIP = 0x40191a →
    wordAt p 0x447aa0 0x447a50

/-- **`DescriptorAt`**, from the main proof's `first_public_pointer` (`frameWord` and `wordAt` are the same
memory read). -/
theorem descriptorAt (coverage : GateTransferCoverage) : DescriptorAt :=
  fun inv sel pc => first_public_pointer coverage inv sel pc

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
