import Hkdf.Proofs.Standard.Traced.Init
import Hkdf.Proofs.Standard.Traced.Layout
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractStart
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.StackCall
import ProvableZdr.Gate.Proof.Crypto.Hkdf.HashSetupPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PadPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.PadRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

private theorem stackMove {pc} (measured : moveAt pc = true) : StackBlockRow HkdfBody.table 528 pc := by
  obtain ⟨x,value,checked,ip,op⟩ := registeredMove measured
  exact .move x value checked ip op

theorem layoutRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
    Hkdf.Proofs.Standard.Initialization.Traced.layoutRows := by
  check_block_rows Hkdf.Proofs.Standard.Initialization.Traced.layoutRows

theorem layoutRows (pc) (member : pc ∈ Hkdf.Proofs.Standard.Initialization.Traced.layoutRows.map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 528 pc := by
  change pc ∈ [0x2000155f, 0x20001564, 0x2000156c, 0x20001571, 0x20001579, 0x2000157e, 0x20001586, 0x2000158b, 0x20001590, 0x20001598, 0x200015a0, 0x200015a5, 0x200015aa, 0x200015b2, 0x200015ba, 0x200015bf, 0x200015c7, 0x200015cc, 0x200015d4, 0x200015d9, 0x200015e1, 0x200015e9, 0x200015f1, 0x200015f9] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x2000155f, 5, .sib 4 none 0 (.d8 48), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 48 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x2000156c, 5, .sib 4 none 0 (.d8 40), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 40 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x20001579, 5, .sib 4 none 0 (.d8 32), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 32 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x20001586, 5, .sib 4 none 0 (.d8 16), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 16 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000158b, 5, .sib 4 none 0 (.d8 24), 64, 1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 24 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact .load ⟨0x200015a0, 5, .sib 4 none 0 (.d8 56), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 56 (by decide) (fun _ => rfl)
  · exact .load ⟨0x200015a5, 5, .sib 4 none 0 (.d8 64), 64, 1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 64 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact .load ⟨0x200015ba, 5, .sib 4 none 0 (.d8 72), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 72 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x200015c7, 5, .sib 4 none 0 (.d8 80), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 80 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x200015d4, 5, .sib 4 none 0 (.d8 88), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 88 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact .registers (next := 0x200015f1) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200015f9) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x200015fe) (action := .keep) (by check_register_row) (fun _ h => h)

theorem layoutStack (pc) (member : pc ∈ Hkdf.Proofs.Standard.Initialization.Traced.layoutRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000155f, 0x20001564, 0x2000156c, 0x20001571, 0x20001579, 0x2000157e, 0x20001586, 0x2000158b, 0x20001590, 0x20001598, 0x200015a0, 0x200015a5, 0x200015aa, 0x200015b2, 0x200015ba, 0x200015bf, 0x200015c7, 0x200015cc, 0x200015d4, 0x200015d9, 0x200015e1, 0x200015e9, 0x200015f1, 0x200015f9] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

private theorem traceFrame {e : Edge} {ret initial} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    {a : BitVec 64} (hit : (stackPtr initial).toNat - 1792 ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat) :
    callFrame .extract e a.toNat := by
  have sp : stackPtr initial = stackPtr e.after := v.registers .rsp
  rw [sp] at hit
  exact Or.inr (Or.inl hit)

private theorem padMove : RegisterEffect.Sequence HkdfBody.table 1 0x2000150b GuardOp.live 0x20001510 GuardOp.live :=
  .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem layoutLoop {u : RamState} (ready : ReadyToStep u) (loaded : ProgramLoaded u)
    (pre : Common.Instructions.RepMovsq.RepMovsqPre 0x200015fe u) (count : (rcx.read u).toNat = 10) :
    CopySite.words.loop u 10 := by
  have code := programText_slice (programLoaded_codeIn loaded) 0x15fe [0xf3,0x48,0xa5] (by decide) (by decide +kernel)
  have rc : rcx.read u = BitVec.ofNat 64 10 := BitVec.eq_of_toNat_eq count
  refine ⟨ready.midRep,pre.df,pre.rip ▸ code.bytesAt,pre.rip ▸ code.low (by decide) (by decide),rc,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | simpa only [count,pre.rip] using pre.srcLow
    | simpa only [count,pre.rip] using pre.dstLow
    | simpa only [count,pre.rip] using pre.srcMem
    | simpa only [count,pre.rip] using pre.dstMem
    | simpa only [count,pre.rip] using pre.disjoint
    | simpa only [count,pre.rip] using pre.dstTables
    | simpa only [count,pre.rip] using pre.dstCode

theorem hmacBase_eq (initial : RamState) : Standard.hmacBase initial = stackPtr initial - BitVec.ofNat 64 400 := by
  change initial.regValue .rsp - 520 + 120 = initial.regValue .rsp - BitVec.ofNat 64 400
  bv_omega

theorem frameBase_328 (initial : RamState) :
    Standard.frameBase initial + BitVec.ofNat 64 328 = stackPtr initial - BitVec.ofNat 64 192 := by
  change initial.regValue .rsp - 520 + BitVec.ofNat 64 328 = initial.regValue .rsp - BitVec.ofNat 64 192
  bv_omega

theorem frameBase_184 (initial : RamState) :
    Standard.frameBase initial + BitVec.ofNat 64 184 = stackPtr initial - BitVec.ofNat 64 336 := by
  change initial.regValue .rsp - 520 + BitVec.ofNat 64 184 = initial.regValue .rsp - BitVec.ofNat 64 336
  bv_omega

/-- The complete Standard HMAC initialization on the paired run: both pad
hashes, the outer pad loop, the context layout and its ten-word copy. -/
theorem initialized (longRows : LongSaltDigestPrefix) {args h} {e : Edge} {ret state initial}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state) :
    ∃ tick t, Covered v tick t ∧ ReadyToStep t ∧ Standard.Initialized initial t (saltOf args) := by
  obtain ⟨p,pre⟩ := facts.valid
  let ctx : Standard.Context initial (saltOf args) _ := ⟨facts.machine.1,facts.machine.2,pre⟩
  have avoid := (pre.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  have outside := (Standard.returnBoundary_valid ctx).2.2
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args facts.machine facts.valid
  obtain ⟨_,_,cursor⟩ := keyCursorAtCall .extract args (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint run
  have stk := stackOfValid .extract facts.valid
  obtain ⟨tick,s,cov,st⟩ := innerStart longRows v facts
  -- inner pad hash
  obtain ⟨t,⟨n,covT⟩,readyT,hashed⟩ := Standard.Initialization.inner_hash_with ctx st.ready st.preserved st.rip
    st.block _ extractInnerHashRows.restrict (fun t => ∃ n, Covered v n t) (by
      intro u c hash bytes steps trace ipU write push one spC dstC inC sha
      have paired := measuredSetupPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
        facts.machine facts.valid facts.footprint cursor _ (HashSetup.covered .extractInner) cov.1
        (trace.mono (fun _ h => traceFrame v facts.call h)) cov.2
      have callState : Covered v (tick+12) u := ⟨cov.1.trans steps,paired⟩
      obtain ⟨t,elapsed,result,returned⟩ := Compression.stackCall (w := .extract) (by decide) rfl v facts.reached
        facts.endpoint facts.call facts.machine facts.valid facts.footprint cursor callState.1 one write
        (depth := 520) push spC (hashOff := 464) dstC (inputOff := 400) inC (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (fun a h page => avoid a h (.inr page)) sha
        (StackPush.register rfl rfl rfl) (callState.atPC (pc := 0x20001506) ipU)
      exact ⟨t,⟨_,callState.1.trans elapsed,returned.paired⟩,result⟩)
  -- outer pad
  obtain ⟨u,t2,move,_,padPre,loop,ready2,outerReady⟩ := Standard.Initialization.outer_pad_exact ctx readyT hashed
  have setup := padMove.run (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint cursor (covT.atPC hashed.rip)
  have atOuter := padPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint cursor .v101510 (wrapperPadRows (by simp)) (covT.1.trans move) padPre
    (fun _ hit => stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 400) (bytes := 64) (by decide) (by decide)
      (by rw [hmacBase_eq] at hit; exact hit)) setup.paired
  have cov2 : Covered v (n+1+112) t2 := ⟨(covT.1.trans move).trans loop,atOuter.paired⟩
  -- outer pad hash
  obtain ⟨t3,⟨n3,cov3⟩,ready3,pads⟩ := Standard.Initialization.outer_hash_with ctx ready2 outerReady
    _ extractOuterHashRows.restrict (fun t => ∃ n, Covered v n t) (by
      intro u c hash bytes steps trace ipU write push one spC dstC inC sha
      have paired := measuredSetupPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
        facts.machine facts.valid facts.footprint cursor _ (HashSetup.covered .extractOuter) cov2.1
        (trace.mono (fun _ h => traceFrame v facts.call h)) cov2.2
      have callState : Covered v (n+1+112+8) u := ⟨cov2.1.trans steps,paired⟩
      obtain ⟨t,elapsed,result,returned⟩ := Compression.stackCall (w := .extract) (by decide) rfl v facts.reached
        facts.endpoint facts.call facts.machine facts.valid facts.footprint cursor callState.1 one write
        (depth := 520) push spC (hashOff := 504) dstC (inputOff := 400) inC (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (fun a h page => avoid a h (.inr page)) sha
        (StackPush.register rfl rfl rfl) (callState.atPC (pc := 0x2000155a) ipU)
      exact ⟨t,⟨_,callState.1.trans elapsed,returned.paired⟩,result⟩)
  -- context layout and copy
  obtain ⟨u4,t4,lay,trace,ready4,loaded4,rep,count,srcU,dstU,iterations,init⟩ :=
    Standard.Initialization.Traced.assemble_with ctx pads _ layoutRegistered.restrict
  have sp3 : stackPtr t3 = stackPtr initial - BitVec.ofNat 64 520 := pads.rsp
  have laid := stackBlockPrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint cursor _ layoutRows layoutStack cov3.1
    (trace.mono (fun _ h => traceFrame v facts.call h)) (depth := 520) sp3 (by decide) (by decide) cov3.2
  have path4 := cov3.1.trans lay
  have repState : Covered v (n3+24) u4 := ⟨path4,laid⟩
  have repeated := CopyRepeat.copyPhasePrefix (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint cursor .words (releasePC := 0x200015fe) ⟨_,rfl,rfl,rfl,rfl⟩
    (repState.atPC rep.rip) path4 rep.rip (count := 10) (BitVec.eq_of_toNat_eq count)
    (fun _ => layoutLoop ready4 loaded4 rep count)
    (boundary_ne_program outside (inProgram_of_textOffset 0x15fe (by decide)))
    (boundary_ne_program outside (inProgram_of_textOffset 0x1601 (by decide))) (by
      intro j hj
      change j < 80 at hj
      apply ScalarStore.watchFootprint facts.footprint cursor
        (keyResidentAtCall .extract v facts.reached facts.endpoint facts.call facts.footprint)
      · have low := rep.srcLow
        rw [count] at low
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [srcU,frameBase_328]
        exact stackBytesInside .extract v facts.call stk (offset := 192) (bytes := 80) (by decide) (by decide)
          ⟨j,hj,rfl⟩) (by
      intro j hj
      change j < 80 at hj
      rw [dstU,frameBase_184]
      exact stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 336) (bytes := 80) (by decide) (by decide) ⟨j,hj,rfl⟩)
  have ten := repeated.paired
  rw [show max 10 1 = 10 by decide] at ten
  exact ⟨_,t4,⟨path4.trans iterations,ten⟩,Hkdf.Proofs.Common.Machine.supportedMachine_readyToStep init.machine,init⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
