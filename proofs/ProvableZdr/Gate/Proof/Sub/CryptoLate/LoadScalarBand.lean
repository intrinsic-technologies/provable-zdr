import ProvableZdr.Gate.Contracts.CallSetup.AgreementPeer
import ProvableZdr.Gate.Contracts.Receive.LoadCryptoStep
import ProvableZdr.Gate.CryptoBridge.AesGcm.CallerMemory
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P03
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P04
import ProvableZdr.Gate.Proof.Sub.CryptoLate.MemcpyKeep

/-! # The LOAD scalar across LOAD's P-256 arm

`ScalarValid s` says the 32 bytes at the session scalar slot 0x451040 are a
valid P-256 secret key. `band_scalar` carries it over LOAD's arm from the tag
branch 0x401dcc to the ECDH CALL 0x402288. Every instruction in the arm writes
only fixed stack slots below 0x451040. The arm makes two CALLs: the SEC1
decoder, whose caller-memory frame keeps the slot, and the 65-byte peer
memcpy, whose writes stay in its destination. -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs CryptoBridge Census CallSetup
open Crypto WriteCensus ProvableZdr.Gate.Contracts.Wire

set_option maxRecDepth 16384

/-- A valid P-256 secret key in the session scalar slot. -/
def ScalarValid (s : KernelState) : Prop :=
  ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk

theorem ScalarValid.of_gateBytes {h s u} (m : Control.MachineControl h u) (sel : Control.selected u)
    (keep : ∀ n < 32, Control.gateByte u (0x451040+n) = Control.gateByte s (0x451040+n))
    (old : ScalarValid s) : ScalarValid u := by
  obtain ⟨sk,valid,size,bytes⟩ := old
  refine ⟨sk,valid,size,?_⟩
  apply Receive.bytesAt_of_gateBytes m sel
  intro n
  rw [keep n.val (size ▸ n.isLt)]
  exact Receive.gateByte_of_bytesAt bytes n.val n.isLt

theorem ScalarValid.of_view {h s u} (m : Control.MachineControl h u) (sel : Control.selected u)
    (view : SameProcessView s u) (old : ScalarValid s) : ScalarValid u :=
  old.of_gateBytes m sel (fun n _ => Receive.byte_view view _)

/-- LOAD's arm from the SEC1 pointer setup to the ECDH CALL. -/
abbrev loadBand (pc : BitVec 64) := 0x401dd2 ≤ pc.toNat ∧ pc.toNat ≤ 0x402288

private def belowScalar : WriteKind → Bool
  | .none => true
  | .const addr width => decide (addr.toNat + width ≤ 0x451040)
  | _ => false

private def bandRow (row : BitVec 64 × WriteKind) : Bool :=
  belowScalar row.2 && (decide (loadBand row.1) || row.1 == 0x401dcc)

private def rows3 := W4011a0P03.entries.filter bandRow
private def rows4 := W4011a0P04.entries.filter bandRow
private def bandPCs : List (BitVec 64) := rows3.map Prod.fst ++ rows4.map Prod.fst

set_option maxRecDepth 32768 in
private theorem bandPredecessors : ProvableZdr.Gate.Proof.Census.All.allEntries.all (fun row =>
    !(rowTargets row.1 row.2).any (fun p => decide (loadBand p)) || bandPCs.contains row.1) = true := by
  decide +kernel

private theorem bandSource {row target} (mem : row ∈ ProvableZdr.Gate.Proof.Census.All.allEntries)
    (hit : target ∈ rowTargets row.1 row.2) (band : loadBand target) : row.1 ∈ bandPCs := by
  have yes : (rowTargets row.1 row.2).any (fun p => decide (loadBand p)) = true :=
    List.any_eq_true.mpr ⟨_,hit,decide_eq_true band⟩
  simpa only [yes,Bool.not_true,Bool.false_or,List.contains_iff_mem] using
    List.all_eq_true.mp bandPredecessors row mem

private theorem bandPC_cases : ∀ p ∈ bandPCs, p = 0x401dcc ∨ loadBand p := by
  intro p mem
  have checked : bandPCs.all (fun p => p == 0x401dcc || decide (loadBand p)) = true := by decide +kernel
  simpa using List.all_eq_true.mp checked p mem

private theorem writes_below {wk : WriteKind} (away : belowScalar wk = true) {s : KernelState} :
    ∀ j < 32, ¬ wk.MayWrite s (0x451040+j) := by
  intro j hj
  cases wk <;> simp only [belowScalar,decide_eq_true_eq,Bool.false_eq_true] at away <;> try contradiction
  case none => exact id
  case const addr width =>
    rintro ⟨n,hn,eq⟩
    have small : n < 2^64 := by omega
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (show addr.toNat + n < 2^64 by omega)] at eq
    omega

private theorem bandStep {h s w i u es} (prior : Invariant installed h s w) (act : Control.selected s)
    (site : s.RIP ∈ bandPCs) (step : Engine.step P s (.run i) = .next u es) :
    ∀ j < 32, Control.gateByte u (0x451040+j) = Control.gateByte s (0x451040+j) := by
  rcases List.mem_append.mp site with in3 | in4
  · obtain ⟨⟨pc,wk⟩,listed,ip⟩ := List.mem_map.mp in3
    obtain ⟨mem,ok⟩ := List.mem_filter.mp listed
    have away : belowScalar wk = true := (Bool.and_eq_true _ _ ▸ ok).1
    intro j hj
    exact (W4011a0P03.write_region _ mem prior act ip.symm step).1 _ (writes_below away j hj)
  · obtain ⟨⟨pc,wk⟩,listed,ip⟩ := List.mem_map.mp in4
    obtain ⟨mem,ok⟩ := List.mem_filter.mp listed
    have away : belowScalar wk = true := (Bool.and_eq_true _ _ ▸ ok).1
    intro j hj
    exact (W4011a0P04.write_region _ mem prior act ip.symm step).1 _ (writes_below away j hj)

private theorem bandContinuation {h f} (mem : f ∈ callStack h) (band : loadBand f.continuation) :
    f.continuation = 0x401f00 ∨ f.continuation = 0x401f36 := by
  obtain ⟨_,_,_,_,_,len⟩ := callStack_origin mem
  obtain ⟨row,listed,ip,size⟩ := gateCallSite_of_length len
  let next (r : GateCallSite) := r.pc.add (BitVec.ofNat 64 r.form.length)
  have checked : gateCallSites.all (fun r => !decide (loadBand (next r)) ||
      (next r == 0x401f00 || next r == 0x401f36)) = true := by
    decide +kernel
  have pc : f.continuation = next row := by simp only [CallFrame.continuation,ip,←size,next]
  have fact := List.all_eq_true.mp checked row listed
  rw [pc] at band ⊢
  simpa [decide_eq_true band] using fact

private theorem lastState {s u edges} (path : DispatcherPath s edges u) :
    s = u ∨ ∃ e ∈ edges, e.after = u := by
  induction path with
  | nil => exact Or.inl rfl
  | cons _ _ _ ih =>
    rcases ih with eq | ⟨e,mem,eq⟩
    · exact .inr ⟨_,List.mem_cons_self,eq⟩
    · exact .inr ⟨e,List.mem_cons_of_mem _ mem,eq⟩

/-- The SEC1 decoder call keeps the scalar slot: its output, stack and arena
are disjoint from the 32 bytes at 0x451040. -/
theorem scalarAcrossSec1_on {h s i u es w} (transfers : PriorTransfers h) (live : Control.LiveCrypto h s)
    (act : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w) (band : loadBand u.RIP)
    (origin : ∀ {pre call tail v}, h = pre ++ call :: tail → Invariant installed pre call.before v →
      Control.selected call.before → call.before.RIP = 0x401efb → ScalarValid call.before) :
    ScalarValid u := by
  letI : Machine.Bindings := Platform.Profile.bindings 0
  obtain ⟨pre,call,tail,im,ret,split,issued,c,trace,inside,r,n,path,atR⟩ := live
  have form := c.cert.covered atR act.1
  have done : Done pid1 c.boundary c.watch c.final u := by
    cases path with
    | last last =>
      obtain ⟨_,own,done⟩ := c.cert.finish atR act.1 form last i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans own.step)
      exact done
    | next first rest =>
      obtain ⟨_,own,next⟩ := c.cert.advance atR act.1 form first i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans own.step)
      have cur := ((c.ownFrame atR own).tables.project KernelData.current (fun _ _ => rfl)).trans act.1
      obtain ⟨_,⟨off,bound,whereAt,_,_⟩,_⟩ := c.formBytes (c.cert.covered next cur)
      rw [(c.active next cur).1.rip] at whereAt
      have away : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
        cases im <;> decide +kernel
      change u.RIP.toNat = im.text.base + off at whereAt
      obtain ⟨lo,hi⟩ := band
      omega
  have returned := (congrArg BitVec.toNat done.pc).trans c.returnPC
  have targets : ∀ row ∈ ReleasePC.cryptoCalls, 0x401dd2 ≤ row.2.2 ∧ row.2.2 ≤ 0x402288 →
      row.1 = 0x401efb ∧ row.2.1 = 0x1017d0 := by decide +kernel
  obtain ⟨pc,entry⟩ := targets _ issued.call (returned ▸ band)
  have image : im = .p256 := by
    obtain ⟨wrapper,text,loc⟩ := issued.image
    change call.after.RIP.toNat = 0x1017d0 at entry
    rw [entry,text] at loc
    cases im with
    | p256 => rfl
    | aesGcm => change 0x1017d0 = 0x30000000 + wrapper.offset at loc; omega
    | hkdf => change 0x1017d0 = 0x20000000 + wrapper.offset at loc; omega
  subst im
  obtain ⟨v,arch⟩ := after.prefix pre.length call (by simp [split])
  have prior : Invariant installed pre call.before v := by simpa [split] using arch
  have active := CallSetup.active issued
  have callTransfers : PriorTransfers pre := by rw [split] at transfers; exact PriorTransfers.prefix transfers
  have regs := (point_prefix_at_call_on .decode callTransfers prior active pc).registers prior issued
  have out : CryptoImage.p256.output call.after = (0x447bb0,73) :=
    Prod.ext regs.output regs.capacity
  have sp : reg call.before .rsp = 0x4479d0 := by
    rw [(call_stack prior.endpoint.refined.machine issued).1]
    simp [show call.before.RIP = 0x401efb from BitVec.toNat_inj.mp pc]
  have stack := issued.stack
  change reg call.after .rsp + 8 = reg call.before .rsp at stack
  have apart : ∀ j < 32, ¬ c.wrapper.writeFootprint (CryptoImage.p256.output call.after)
      (reg call.after .rsp) (reg call.before .rsp) (0x451040+j) := by
    intro j bound
    rw [out,sp,show reg call.after .rsp = 0x4479c8 by omega]
    apply Receive.crypto_outside_footprint (outHi := 0x447bf9) <;> omega
  let last : Edge := ⟨s,.run i,u,es⟩
  have frame := c.caller_memory_until_return (Refined.soloAtCryptoCall prior issued)
    (acceptedEdges_snoc trace step) 0x451040 32 (by decide) apart
  have memoryEq : memory u pid1 0x451040 32 = memory call.after pid1 0x451040 32 := by
    rcases frame with ⟨keep,_⟩ | ⟨front,rest,z,hist,part,back,keep⟩
    · exact keep.2
    · have selZ := back.user.choose.selected
      rcases lastState part with eq | ⟨e,mem,eq⟩
      · subst z
        exact (c.inside c.entry selZ ⟨back.pc,back.sp⟩).elim
      · have member : e ∈ tail ++ [last] := hist ▸ List.mem_append_left _ mem
        rcases List.mem_append.mp member with earlier | final
        · exact (inside e earlier (eq ▸ selZ) (eq ▸ ⟨back.pc,back.sp⟩)).elim
        · obtain rfl := List.mem_singleton.mp final
          change u = z at eq
          rw [eq]
          exact keep.2
  obtain ⟨sk,valid,size,bytes⟩ := origin split prior active (BitVec.toNat_inj.mp pc)
  refine ⟨sk,valid,size,?_⟩
  have pushed := call_preserves_buffer prior.endpoint.refined.machine issued (by omega)
    (by omega) bytes
  simpa only [bytesAt,size,memoryEq] using pushed

/-- The peer memcpy returns to 0x401f36 with the scalar slot untouched. -/
theorem scalarAfterCopy_on {h s w i u es v} (transfers : PriorTransfers h)
    (frames : CallSetup.FramesAt (h ++ [⟨s,.run i,u,es⟩]))
    (inv : Invariant installed h s w) (sel : Control.selected s) (ret : Pid1Phase.RetSuccessor s)
    (step : Engine.step P s (.run i) = .next u es) (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (arrived : parentAt u 0x401f36)
    (origin : ∀ {pre call tail v}, h = pre ++ call :: tail → Invariant installed pre call.before v →
      Control.selected call.before → call.before.RIP = 0x401f30 → ScalarValid call.before) :
    ScalarValid u := by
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
  obtain ⟨_,op,ip⟩ := memcpyFrameInterval (pre := pre ++ [f.edge]) solo entry interval path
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
  obtain ⟨_,activeU,_,_,returned,_,_⟩ := Receive.memcpy_ret_step inv.endpoint.refined.machine sel atRet step
  have callTransfers : PriorTransfers pre := by rw [split] at transfers; exact PriorTransfers.prefix transfers
  obtain ⟨si,di,dx⟩ := peerCopyArguments_on callTransfers prior active pc
  have src : f.edge.after.regValue .rsi = BitVec.ofNat 64 0x447bb8 := (regs 6 (by decide)).trans si
  have dst : f.edge.after.regValue .rdi = BitVec.ofNat 64 0x447a50 := (regs 7 (by decide)).trans di
  have n : f.edge.after.regValue .rdx = 65 := (regs 2 (by decide)).trans dx
  have keep := keepAtRet (pre := pre ++ [f.edge]) (src := 0x447bb8) (dst := 0x447a50)
    (by decide) solo entry src dst n interval path (by simpa [List.append_assoc] using full)
  obtain ⟨sk,valid,size,bytes⟩ := origin split prior active pc
  refine ⟨sk,valid,size,?_⟩
  apply Receive.bytesAt_of_gateBytes after.endpoint.refined.machine activeU
  intro q
  have bound : q.val < 32 := size ▸ q.isLt
  have unchanged : Control.gateByte f.edge.after (0x451040+q.val) =
      Control.gateByte f.edge.before (0x451040+q.val) := by
    apply Receive.gateByte_applyByteStores_outside prior.endpoint.refined.machine active ext
    intro x hx hit
    have checked : (writeBytes ⟨(Operand.mem 0x4479c8 : Operand 64), (0x401f30 : BitVec 64) + 6⟩).all
        (fun v => decide (v.1 < 0x451040)) = true := by decide +kernel
    have low := of_decide_eq_true (List.all_eq_true.mp checked x hx)
    omega
  have result := keep (0x451040+q.val) (.inr (by omega)) _
    (unchanged.trans (Receive.gateByte_of_bytesAt bytes q.val q.isLt))
  simpa only [Control.gateByte,returned] using result

/-- The scalar over LOAD's arm, from its value at the tag branch, on a prefix-closed history
predicate with `PastFacts` and the frames of its earlier gate RETs. -/
theorem band_scalar_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    (frames : ∀ {h}, Q h → Census.FramesAt h)
    (entry : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x401dcc → ScalarValid s) :
    ∀ (n : Nat) {h s w}, h.length ≤ n → Q h → Invariant installed h s w →
      ∀ ctx, Control.scrubContext s = some ctx → loadBand ctx.RIP → Solo pid1 s ∧ ScalarValid s := by
  intro n
  induction n with
  | zero =>
    intro h s w len q inv ctx seen band
    cases hreach : inv.reached with
    | boot ok loaded =>
      have ip := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
        (boot_pid1_process loaded).2 ctx seen
      exact ((by decide : ¬ loadBand 0x400000) (ip ▸ band)).elim
    | snoc => simp at len
  | succ n ih =>
    intro h s w len q inv ctx seen band
    cases hreach : inv.reached with
    | boot ok loaded =>
      have ip := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
        (boot_pid1_process loaded).2 ctx seen
      exact ((by decide : ¬ loadBand 0x400000) (ip ▸ band)).elim
    | @snoc hist src d _ es _ step =>
      let e : Edge := ⟨src,d,s,es⟩
      obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
      have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
      have short : hist.length ≤ n := by simp at len; omega
      have qs : Q hist := L.trunc q
      have mi : MachineInv src := (L.past q).last (e := e)
      have earlier {pre : List Edge} {call : Edge} {tail : List Edge} {v' : Cursor} (split : hist = pre ++ call :: tail)
          (old : Invariant installed pre call.before v') (sel : Control.selected call.before)
          (inArm : loadBand call.before.RIP) : ScalarValid call.before :=
        (ih (by rw [split] at short; simp at short; omega) (L.cut qs split) old _
          (Control.activeContext sel.1 sel.2) inArm).2
      by_cases own : ∃ i, d = .run i ∧ Control.selected src
      · obtain ⟨i,rfl,act⟩ := own
        rcases pid1_run_row_or_syscall prior act step with row | ⟨task,entry',found,phase,_⟩
        case inr => simp [Control.scrubContext,found,phase,bind,Option.bind] at seen
        have activeU : Control.selected s := ⟨row.current.trans act.1,by rw [row.task]; exact act.2⟩
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext activeU.1 activeU.2))
        change loadBand s.RIP at band
        refine ⟨dispatcher_solo inv.endpoint activeU ?_,?_⟩
        · obtain ⟨lo,hi⟩ := band
          unfold ChildWindow ReleasePC.parentStart ReleasePC.overflowCleanup ReleasePC.noChild
          omega
        rcases prior.endpoint.refined.machine.control act with gate | live
        · have arrived := parentAt_selected activeU
          rcases gateSourceProperty_or_return_at (fun p => p ∈ bandPCs) (L.bound qs prior act)
              prior gate act step arrived (fun _ mem hit => bandSource mem hit band) with site | ⟨ret,word⟩
          · have old : ScalarValid src := by
              rcases bandPC_cases _ site with tag | inArm
              · exact entry qs prior act tag
              · exact (ih short qs prior _ (Control.activeContext act.1 act.2) inArm).2
            exact old.of_gateBytes inv.endpoint.refined.machine activeU (bandStep prior act site step)
          · obtain ⟨f,older,head,top,saved⟩ := frames q (pre := hist) (tail := []) rfl act ret
            have land := (saved.stackTop_eq act top).symm.trans word
            rcases bandContinuation (head ▸ List.mem_cons_self) (land ▸ band) with sec1 | copy
            · have pc := land.symm.trans sec1
              rw [pc] at arrived
              exact (gateRet_not_cryptoContinuation (pc := 0x401efb) (dst := 0x1017d0) prior act ret step
                arrived head top saved (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (by decide +kernel) (by decide)).elim
            · have pc := land.symm.trans copy
              rw [pc] at arrived
              exact scalarAfterCopy_on (L.past qs).1 (frames q) prior act ret step inv arrived
                (fun split old sel ip => earlier split old sel (by rw [ip]; decide))
        · exact scalarAcrossSec1_on (L.past qs).1 live act step inv band
            (fun split old sel ip => earlier split old sel (by rw [ip]; decide))
      · have kept := (nonPid1Frame_step handlers prior mi step
            (fun i eq act => own ⟨i,eq,act⟩)).1
        rcases kept.visible ctx seen with same | ⟨task,entry',val,found,held,rfl⟩
        · obtain ⟨solo,old⟩ := ih short qs prior ctx same band
          obtain view | bad := solo.interleaving (fun _ _ => False)
            (fun i eq _ => own ⟨i,eq,Receive.selected_of_solo solo⟩) step
          · have soloU := view.solo solo
            exact ⟨soloU,old.of_view inv.endpoint.refined.machine (Receive.selected_of_solo soloU) view⟩
          · exact bad.elim
        · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries
            (mi.pid1Ctx.2 task found) held
          change loadBand entry'.returnPoint.rip at band
          rw [ret] at band
          have checked : syscallPCs.all (fun p => !decide (loadBand (p.add 2))) = true := by decide +kernel
          have no := List.all_eq_true.mp checked site regs.site
          rw [decide_eq_true band] at no
          contradiction

/-- The scalar over LOAD's arm, from its value at the tag branch. -/
theorem band_scalar (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (transfers : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    (frames : ∀ {h s w}, Invariant installed h s w → Census.FramesAt h)
    (entry : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401dcc → ScalarValid s) :
    ∀ (n : Nat) {h s w}, h.length ≤ n → Invariant installed h s w →
      ∀ ctx, Control.scrubContext s = some ctx → loadBand ctx.RIP → Solo pid1 s ∧ ScalarValid s := by
  intro n h s w len inv
  exact band_scalar_when (Q := fun g => PastFacts g ∧ Census.FramesAt g)
    ⟨fun q => ⟨q.1.trunc, CallSetup.FramesAt.prefix q.2⟩, fun q => q.1⟩ handlers (fun q => q.2)
    (fun _ inv sel pc => entry inv sel pc) n len ⟨PastFacts.of_global rmi transfers inv, frames inv⟩ inv

end ProvableZdr.Gate.Proof.Sub.CryptoLate
