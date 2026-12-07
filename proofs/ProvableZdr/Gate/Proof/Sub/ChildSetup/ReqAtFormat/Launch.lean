import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400014
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P07
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400980P1
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderedFields
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Kept.RequestKind
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Dead
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Rows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Open

/-! # The authenticated request at the launch header

PID 1 reaches the launch header `0x400eb5` only by falling through the `je` at `0x400eaf`, after
`record_phase` returned non-negative for a REQ record: the in-place AES-GCM open at `0x401256`
(`%r8 = 0x4510c8`) succeeded on the 1048-byte body that the monitor dispatched in `.ready keys i`.
So the receive buffer holds the plaintext of the request that started the active attempt.

`reqAtFormatEntry` feeds the fork step of the history induction, so this file and everything it
imports sit below `Machine.HistoryInduction`: the statement takes the source facts of the header
state, and its proof uses only them and lemmas below the induction.

The proof walks back from the header along the rows of `Launch/Rows.lean`:

* `tailRow` to the `js` at `0x400ea5`. The `js` was not taken, so `record_phase`'s result in
  `%rax` is non-negative (`signAtJs`).
* `restoredRow`, `savedRow` and `statusRow` carry that `%rax` back through `record_phase`'s tail
  and `gate_phase`'s epilogue to one of the two instructions that set it. The negative exit
  `0x4057dd` sets `-1`, so it is the accepted arm `0x4030e0`. The two other jumps into the epilogue
  are the dead exits of `Launch/Dead.lean`.
* `openedRow` from `0x4030e0` to the return of the GCM open, where `openedAtReturn` gives the
  record PID 1 passed to the call, the session's account of it and the open's result.

PID 1 completes no call on any of these edges, so the session's account of the record
(`Started`) holds at the header. An attempt is active there, so the session is starting one: the
record is a REQ record, its plaintext is the request of the active attempt, and the open wrote it
to `0x4510c8`, where the rows keep it.

Two premises feed this proof: the wire link at the REQ/END entry (`reqEntryWire`,
`Launch/EntryWire.lean`) and the two dead exits (`deadExits`, `Launch/Dead.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs Census CallSetup CryptoBridge
open Sub.Kept Sub.SealSite
open Pid1Entries.Request (chain)

set_option maxRecDepth 100000

/-- An accepted REQ record's plaintext is the GCM open of its ciphertext. -/
theorem openReq_gcm {keys : Keys} {index : Nat} {f : Frame} {plain : ByteArray}
    (hit : openReq keys index f = some plain) :
    Hpke.gcmOpen keys.req (nonce 0 index) reqAAD (f.body.extract 8 f.body.size) = some plain := by
  unfold openReq at hit
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
  obtain ⟨_, _, value⟩ := hit
  exact value

/-- At the `js` of `gate_main` the sign flag is the sign of `%rax`: the instruction before it is
`test %rax,%rax` at `0x400ea2`. -/
theorem signAtJs {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400ea5) :
    (StatusFlags.ofRFLAGS s.RFLAGS).SF = (s.regValue .rax).msb := by
  obtain ⟨_, e, _, _, _, _, ie, _, se, pe, re, _, afterE⟩ := preceding inv src sel 0x400ea2 _ pc
    (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  have eff := (F400980P1.row400ea2.step ie.endpoint.refined.machine se pe re).1
  have ctx := afterE (Receive.selected_of_tables se (kernelTables_of_effect eff))
  have flags : s.RFLAGS = e.after.RFLAGS := congrArg ThreadContext.RFLAGS ctx
  have rax : s.regValue .rax = e.after.regValue .rax :=
    congrArg (fun t : ThreadContext => t.get .rax) ctx
  have keep : e.after.regValue .rax = e.before.regValue .rax :=
    RegRows.R400980P1.reg400ea2 ie se (by rw [pe]; rfl) re .rax (by decide)
  have sf := eff.flags.2.2.2.2.1
  change (StatusFlags.ofRFLAGS e.after.RFLAGS).SF =
    (e.before.regValue .rax &&& e.before.regValue .rax).msb at sf
  simp only [BitVec.and_self] at sf
  rw [flags, rax, keep]
  exact sf

/-- An address of the plaintext is one of the rows' kept bytes. -/
private theorem plainQ {r : Row} (bytesOf : r.bytes = plainBytes) {a : Nat} (lo : 0x4510c8 ≤ a)
    (hi : a < 0x4514c8) : r.Q a :=
  ⟨(0x4510c8, 0x4514c8), by rw [bytesOf]; exact List.mem_singleton_self _, lo, hi⟩

/-- At the launch header the receive buffer holds the request of the active attempt. -/
theorem plainAtLaunch {h s w i}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : Control.selected s) (pc : s.RIP = 0x400eb5)
    (active : (monAt installed h).active = some i) :
    ∃ plain weights, ChildFds.ForkRequest h i plain weights ∧ bytesAt s 0x4510c8 plain := by
  -- the fall-through of the `js` at `0x400ea5`
  have onA : ∃ p ∈ tailRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400eab, 0x400eb5, []⟩, by simp [tailRow], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨hA, eA, _, iA, restA, splitA, invA, srcA, selA, ⟨pA, memA, posA⟩, stA, _, bytesA, quietA,
    stayA⟩ := rowSource tailRow tailRow_closed rfl rfl (by simp [tailRow]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) inv src selected onA
  obtain rfl := List.mem_singleton.mp memA
  have ipA : eA.before.RIP = 0x400ea5 := BitVec.eq_of_toNat_eq (rip_of_on posA).1
  have jump := Receive.jumpForm_step_exact (.jcc32 8 0x15a) invA.endpoint.refined.machine selA
    (by rw [ipA]; decide) (by rw [ipA]; decide) (by rw [ipA]; decide +kernel) stA
  have selA' : Control.selected eA.after :=
    Receive.selected_of_tables selA (by unfold KernelTables; rw [jump.2.1])
  have sf : (StatusFlags.ofRFLAGS eA.before.RFLAGS).SF = false := by
    cases taken : (StatusFlags.ofRFLAGS eA.before.RFLAGS).SF with
    | false => rfl
    | true =>
      have target : eA.after.RIP = if condHolds 8 (StatusFlags.ofRFLAGS eA.before.RFLAGS)
          then (JumpForm.jcc32 8 0x15a).target eA.before.RIP
          else BitVec.add eA.before.RIP (BitVec.ofNat 64 (JumpForm.jcc32 8 0x15a).length) :=
        jump.2.2.2
      have cond : condHolds 8 (StatusFlags.ofRFLAGS eA.before.RFLAGS) = true := taken
      simp only [cond, ↓reduceIte, ipA] at target
      have ipU : eA.after.RIP.toNat = 0x401005 := by rw [target]; decide +kernel
      obtain ⟨g, p, mem, onp⟩ := after_anchor_on inv (here_capture selected) onA splitA stayA selA'
        (by rw [ipU]; decide +kernel)
      exact (not_on_of_all (L := tailRow.live ++ tailRow.anchors) (pc := 0x401005) (by decide)
        (show (ThreadContext.capture eA.after).RIP.toNat = 0x401005 from ipU) ⟨p, mem, onp⟩).elim
  have sign : (eA.before.regValue .rax).msb = false := (signAtJs invA srcA selA ipA).symm.trans sf
  -- `%rax` back to `mov %r11,%rax` at `0x400043`
  have onB : ∃ p ∈ restoredRow.live, onSpan hA (ThreadContext.capture eA.before) p :=
    ⟨⟨0x400ea2, 0x400ea5, []⟩, by simp [restoredRow],
      by change _ ≤ eA.before.RIP.toNat; rw [ipA]; decide,
      by change eA.before.RIP.toNat ≤ _; rw [ipA]; decide, List.nil_prefix⟩
  obtain ⟨hB, eB, _, iB, restB, splitB, invB, srcB, selB, ⟨pB, memB, posB⟩, stB, regsB, bytesB,
    quietB, _⟩ := rowSource restoredRow restoredRow_closed rfl rfl (by simp [restoredRow])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) invA srcA selA onB
  obtain rfl := List.mem_singleton.mp memB
  have ipB : eB.before.RIP = 0x400043 := BitVec.eq_of_toNat_eq (rip_of_on posB).1
  have movB : eB.after.regValue .rax = eB.before.regValue .r11 :=
    (F400014.row400043.step invB.endpoint.refined.machine selB ipB stB).1.writes
  -- `%r11` back to `mov %rax,%r11` at `0x40002a`
  have onC : ∃ p ∈ savedRow.live, onSpan hB (ThreadContext.capture eB.before) p :=
    ⟨⟨0x40002d, 0x400043, [0x400e9d]⟩, by simp [savedRow],
      by change _ ≤ eB.before.RIP.toNat; rw [ipB]; decide,
      by change eB.before.RIP.toNat ≤ _; rw [ipB]; decide, posB.2.2⟩
  obtain ⟨hC, eC, _, iC, restC, splitC, invC, srcC, selC, ⟨pC, memC, posC⟩, stC, regsC, bytesC,
    quietC, _⟩ := rowSource savedRow savedRow_closed rfl rfl (by simp [savedRow])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) invB srcB selB onC
  obtain rfl := List.mem_singleton.mp memC
  have ipC : eC.before.RIP = 0x40002a := BitVec.eq_of_toNat_eq (rip_of_on posC).1
  have movC : eC.after.regValue .r11 = eC.before.regValue .rax :=
    (F400014.row40002a.step invC.endpoint.refined.machine selC ipC stC).1.writes
  -- `%rax` back to the instruction of `gate_phase` that set it
  have onD : ∃ p ∈ statusRow.live, onSpan hC (ThreadContext.capture eC.before) p :=
    ⟨⟨0x400025, 0x40002a, [0x400e9d]⟩, by simp [statusRow],
      by change _ ≤ eC.before.RIP.toNat; rw [ipC]; decide,
      by change eC.before.RIP.toNat ≤ _; rw [ipC]; decide, posC.2.2⟩
  obtain ⟨hD, eD, _, iD, restD, splitD, invD, srcD, selD, ⟨pD, memD, posD⟩, stD, regsD, bytesD,
    quietD, _⟩ := rowSource statusRow statusRow_closed rfl rfl deadExits
      (by decide +kernel) (by decide +kernel) (by decide +kernel) invC srcC selC onD
  have raxChain : eA.before.regValue .rax = eD.after.regValue .rax := by
    rw [regsB .rax (by simp [restoredRow]), movB, regsC .r11 (by simp [savedRow]), movC,
      regsD .rax (by simp [statusRow])]
  simp only [statusRow, List.mem_cons, List.not_mem_nil, or_false] at memD
  rcases memD with rfl | rfl
  · -- the negative exit sets `-1`
    have ipD : eD.before.RIP = 0x4057dd := BitVec.eq_of_toNat_eq (rip_of_on posD).1
    have minus : eD.after.regValue .rax = BitVec.signExtend 64 (4294967295 : BitVec 32) :=
      (F4011a0P18.row4057dd.step invD.endpoint.refined.machine selD ipD stD).1.writes
    rw [raxChain, minus] at sign
    exact absurd sign (by decide)
  -- the accepted arm, back to the open's return
  have ipD : eD.before.RIP = 0x4030e0 := BitVec.eq_of_toNat_eq (rip_of_on posD).1
  have onE : ∃ p ∈ openedRow.live, onSpan hD (ThreadContext.capture eD.before) p :=
    ⟨.at 0x4030e0 chain, by simp [openedRow],
      by change _ ≤ eD.before.RIP.toNat; rw [ipD]; decide,
      by change eD.before.RIP.toNat ≤ _; rw [ipD]; decide, posD.2.2⟩
  obtain ⟨hE, eE, _, restE, iE, splitE, invE, decE, selE, anchE, _, bytesE, stayE, _⟩ :=
    rowHolds openedRow openedRow_closed rfl (by simp [openedRow]) (by decide +kernel)
      (by decide +kernel) invD srcD _ (here_capture selD) onE
  have quietE := since_quiet (r := openedRow) (by decide +kernel) (splitE ▸ srcD) decE stayE
  rcases anchE with ⟨_, p, mem, _⟩ | ⟨p, mem, pre, call, tail, im, ret, _, cc, stack, pos, live, rip⟩
  · simp [openedRow] at mem
  obtain rfl := List.mem_singleton.mp mem
  have callPc := (rip_of_on pos).1
  have table : ∀ row ∈ ReleasePC.cryptoCalls, row.1 = 0x401256 → row.2.2 = 0x40125b := by
    decide +kernel
  obtain rfl : ret = 0x40125b := table _ cc.call callPc
  have chainH : 0x401256 :: chain <+: callSites hE := by
    rw [callSites_of stack]
    apply List.cons_prefix_cons.mpr
    exact ⟨callPc.symm, pos.2.2⟩
  obtain ⟨_, next⟩ := PhaseSrc.after_inv invD splitE
  have eEq : eE = ⟨eE.before, .run iE, eE.after, eE.events⟩ := by
    cases eE; simp only at decE ⊢; rw [decE]
  obtain ⟨a, started, opened⟩ := openedAtReturn invE (src_prefix srcD splitE) live selE.1
    (PhaseSrc.anchor_step invD splitE decE) (by rw [rip]; rfl) chainH (eEq ▸ next)
  rw [← eEq] at started
  -- the session's account of the record, carried to the header
  have atD : Started a hD := by
    rw [splitE, ← List.singleton_append, ← List.append_assoc]
    exact started.keep restE (fun y hy => quietE y (List.mem_cons_of_mem _ hy))
  have atC : Started a hC := by rw [splitD]; exact atD.keep _ quietD
  have atB : Started a hB := by rw [splitC]; exact atC.keep _ quietC
  have atA : Started a hA := by rw [splitB]; exact atB.keep _ quietB
  have atHeader : Started a h := by rw [splitA]; exact atA.keep _ quietA
  obtain ⟨keys', i', phase⟩ : ∃ k j, (monAt installed h).session.phase = .starting k j := by
    rcases atHeader.idle with none | starting
    · rw [active] at none; cases none
    · exact starting
  obtain rfl : i' = i := by
    have now := (Launch.monAt_starting_invariants inv.endpoint.monitor phase).2.1
    rw [active] at now
    exact (Option.some.inj now).symm
  obtain ⟨fin, idx, plain, weights, hit, request⟩ := atHeader.request keys' i' phase
  have result := opened fin
  unfold Receive.OpenReturn at result
  rw [openReq_gcm hit] at result
  have size : plain.size = 1024 := forkRequestSize request
  -- the plaintext, kept from the open's return to the header
  refine ⟨plain, weights, idx ▸ request,
    Receive.bytesAt_of_gateByte_eq result.2 (by omega) (fun k lt => ?_)⟩
  have lo : 0x4510c8 ≤ 0x4510c8 + k := by omega
  have hi : 0x4510c8 + k < 0x4514c8 := by omega
  rw [bytesA _ (plainQ rfl lo hi),
    unwritten WriteCensus.W400980P1.write400ea5 invA selA ipA stA,
    bytesB _ (plainQ rfl lo hi),
    unwritten WriteCensus.W400014.write400043 invB selB ipB stB,
    bytesC _ (plainQ rfl lo hi),
    unwritten WriteCensus.W400014.write40002a invC selC ipC stC,
    bytesD _ (plainQ rfl lo hi),
    unwritten WriteCensus.W4011a0P07.write4030e0 invD selD ipD stD,
    bytesE _ (plainQ rfl lo hi)]

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
