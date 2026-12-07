import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import ProvableZdr.Gate.CryptoBridge.Walk.ConditionalMove
import P256.Proofs.Sec1Serialize.Tail.Selection

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1Serialize LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

private abbrev sourceByte : ScalarLoad := ⟨0x1111a0,8,.sib 4 (some 2) 0 (.d32 199),8,6⟩
private abbrev saveByte : ScalarStore := ⟨0x1111a8,4,.sib 4 none 0 (.d8 11),8,.move (.reg 0)⟩
private abbrev zeroByte : ScalarLoad := ⟨0x1111ac,8,.sib 4 (some 2) 0 (.d32 128),8,7⟩
private abbrev flagByte : ScalarLoad := ⟨0x1111b4,6,.sib 4 none 0 (.d8 11),8,8⟩
private abbrev selectedByte : ScalarStore := ⟨0x1111c0,5,.sib 4 (some 2) 0 (.d8 16),8,.move (.reg 6)⟩

private abbrev PreservesIndex {text} (tbl : BodyTable text) (pc : BitVec 64) : Prop :=
  ∀ reg ∈ ([4,2] : List (BitVec 5)), ∃ row, tbl.lookup pc.toNat = some row ∧
    ∀ k : KernelState, Component.reg reg ∉ (row.effect k).components

local macro "keeps_index" : tactic => `(tactic| (
  intro reg hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr <;> subst reg <;> exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩))

private theorem indexedSlot {s r : RamState} {index disp : Nat}
    (rsp : stackPtr r = stackPtr s - 312) (counter : r.regValue .rdx = BitVec.ofNat 64 index)
    (fits : disp ≤ 312) (small : index ≤ 312-disp) :
    stackPtr r + (r.regValue .rdx <<< 0) + BitVec.ofNat 64 disp =
      stackPtr s - BitVec.ofNat 64 (312-disp-index) := by
  rw [counter,BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 index),← BitVec.add_assoc]
  rw [ScalarFrame.scalar_stack_address rsp (by decide) fits]
  exact Selection.sub_add_index _ small (Nat.lt_of_le_of_lt (Nat.sub_le 312 disp) (by decide))

/-- The serializer selects one byte with two indexed loads, a conditional
move, and an indexed store. Its final conditional jump follows the raw loop
counter on every reached machine. -/
theorem serializerIteration {h e ret state initial f g n m first j s t bytes infinity index live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a)
    (loop : Selection.LoopState s t (returnBoundary initial) bytes infinity index) (bound : index < 65)
    (base : BodyAt w key v j 0x1111a0 live) :
    ∃ u, Advances (returnBoundary initial) 10 t u ∧ Selection.LoopState s u (returnBoundary initial) bytes infinity (index+1) ∧
      BodyAt w key v (j+10) (if index+1 < 65 then 0x1111a0 else 0x1111ce) GuardOp.live := by
  obtain ⟨a,four,loaded⟩ := Selection.load_byte_exact pre loop bound
  obtain ⟨b,three,stored⟩ := Selection.store_selected_exact pre loaded bound
  obtain ⟨u,last,next⟩ := Selection.advance_index_exact pre stored bound
  have ten : Advances (returnBoundary initial) 10 t u := (four.trans three).trans last
  let positions tick := ∀ reg ∈ ([4,2] : List (BitVec 5)), ∀ {r p k},
    KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k →
      r.GPR[gprIndex reg] = t.GPR[gprIndex reg]
  have keep {tick pc target before after} (atRow : BodyAt w key v tick pc before)
      (later : BodyAt w key v (tick+1) target after) (old : positions tick) (row : PreservesIndex table pc) :
      positions (tick+1) := by
    intro reg member
    exact RegisterEffect.AtPC.keepRegister src atRow later (old reg member)
      ((forWrapper image (fun tbl => PreservesIndex tbl pc) row) reg member)
  have start : positions j := by
    intro reg _ r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
    rfl
  have p1 := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered past pre.stack inside sourceByte
    (forWrapper image (fun tbl => sourceByte.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) base
    (offset := 113-index) (fun here => indexedSlot (disp := 199) ((start 4 (by simp) here).trans loop.stage.rsp)
      ((start 2 (by simp) here).trans loop.counter) (by decide) (by omega)) (by omega) (by change 1 ≤ _; omega)
  have pos1 := keep base p1 start (by keeps_index)
  have p2 := RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered (by omega) pre.stack inside saveByte
    (forWrapper image (fun tbl => saveByte.Registered tbl) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)) rfl p1
    (offset := 301) (fun here => ScalarFrame.scalar_stack_address (offset := 11)
      ((pos1 4 (by simp) here).trans loop.stage.rsp) (by decide) (by decide))
    (pre.avoids _ (by simp)) (by decide) (by decide) (by decide)
  have pos2 := keep p1 p2 pos1 (by keeps_index)
  have p3 := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered (by omega) pre.stack inside zeroByte
    (forWrapper image (fun tbl => zeroByte.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) p2
    (offset := 184-index) (fun here => indexedSlot (disp := 128) ((pos2 4 (by simp) here).trans loop.stage.rsp)
      ((pos2 2 (by simp) here).trans loop.counter) (by decide) (by omega)) (by omega) (by change 1 ≤ _; omega)
  have pos3 := keep p2 p3 pos2 (by keeps_index)
  have p4 := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered (by omega) pre.stack inside flagByte
    (forWrapper image (fun tbl => flagByte.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) p3
    (offset := 301) (fun here => ScalarFrame.scalar_stack_address (offset := 11)
      ((pos3 4 (by simp) here).trans loop.stage.rsp) (by decide) (by decide)) (by decide) (by decide)
  have pos4 := keep p3 p4 pos3 (by keeps_index)
  have p5 : BodyAt w key v (j+5) 0x1111bd GuardOp.live := p4.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ h => h)
  have p6 : BodyAt w key v (j+6) 0x1111c0 GuardOp.live := by
    have rows := forWrapper (key := key) image
      (fun {text} body => ∃ row : LinkedRule text, body.lookup 0x1111bd = some row ∧
        ScalarStore.ordinaryTag row = true ∧
        (row.ramGuard,row.guard) = (fun r => r.RIP = 0x1111bd,fun k => k.RIP = 0x1111bd) ∧
        (row.ramEffect,row.effect) =
          (Lift.atFlags (condHolds 5) (cmovR32R32Effect 0x1111bd 3 6 7),
           Lift.atFlags (condHolds 5) (cmovR32R32Effect 0x1111bd 3 6 7)) ∧
        (refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15)) = true)
      ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨row,found,tag,guards,effects,encoding⟩ := rows
    exact p5.conditionalMove32 key v rc ep call machine valid fp src
      (cc := 5) (dst := 6) (source := 7) found tag guards effects (by decide) encoding
  have pos5 := keep p4 p5 pos4 (by keeps_index)
  have pos6 := keep p5 p6 pos5 (by keeps_index)
  have p7 := RegisterEffect.AtPC.storeCalleeSlot key v rc ep call machine valid fp src entered (by omega) pre.stack inside selectedByte
    (forWrapper image (fun tbl => selectedByte.Registered tbl) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl)) rfl p6
    (offset := 296-index) (fun here => indexedSlot (disp := 16) ((pos6 4 (by simp) here).trans loop.stage.rsp)
      ((pos6 2 (by simp) here).trans loop.counter) (by decide) (by omega))
    (pre.avoids _ (by simp)) (by omega) (by change 1 ≤ _; omega) (by decide)
  have stack : StackAt (w := w) (key := key) v s (j+7) 0x1111c5 GuardOp.live 312 :=
    ⟨p7,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans ((toT.trans four).trans three)); exact stored.stage.rsp⟩
  have inc : RegisterEffect.DeadBlock table 1 0x1111c5 0x1111c8 :=
    .last (RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)
  have p8 := StackAt.deadBlock key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.DeadBlock tbl 1 0x1111c5 0x1111c8) inc) stack
  have p9 : BodyAt w key v (j+9) 0x1111cc GuardOp.live := p8.atPC.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ _ => trivial)
  exact ⟨u,ten,next,p9.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 2 (-46))
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨u,toT.trans ten,next.rip⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
