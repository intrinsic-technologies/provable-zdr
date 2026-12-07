import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerSlice
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerStore

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplySetup
open Spec Spec.Gate LinuxUser X86 X86Proofs CallSetup CryptoBridge Sub.Kept Caller

def pcs : List (BitVec 64) := [0x402f01, 0x402f04, 0x402f0a, 0x402f12, 0x402f18, 0x402f1e, 0x402f26, 0x402f2e, 0x402f3a, 0x402f42, 0x402f4a]

private theorem regular : Regular pcs := by
  intro h s w i u es inv sel hit st
  simp only [pcs, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · exact regularFast Census.F4011a0P07.row402f01 inv sel ip st
  · exact regularJump (.jcc32 5 0x28d3) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f0a inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f12 inv sel ip st
  · exact regularJump (.jcc32 3 0x28bf) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f1e inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f26 inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f2e inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f3a inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f42 inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f4a inv sel ip st

theorem reached : StraightHistory pcs 0x402f01 0x402f52 := by
  intro h s w iv sel ip
  apply Caller.history (rest := [0x402f04, 0x402f0a, 0x402f12, 0x402f18, 0x402f1e, 0x402f26, 0x402f2e, 0x402f3a, 0x402f42, 0x402f4a]) _ _ _ _ _ _ (@regular) _ iv sel ip
  · unfold ProtectedInterior; decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · decide
  · exact List.all_eq_true.mp (show pcs.all (fun pc => gateKeepsFrames pc.toNat) = true by decide +kernel)


theorem values {start finish} (tr : Trace pcs start finish) (base : start.regValue .rbx = 0x44e040)
    {h} (m : Control.MachineControl h finish) (selected : Control.selected finish) :
    start.regValue .rax = 0 ∧ ∀ raw : ByteArray, raw.size ≤ 12288 →
      wordAt start 0x447a68 raw.size → bytesAt start 0x44e040 raw →
      Args finish 0x447b10 0x447a50 0x44e040 raw 0 := by
  obtain ⟨s1, op0, tr⟩ := tr.split
  obtain ⟨s2, op1, tr⟩ := tr.split
  obtain ⟨s3, op2, tr⟩ := tr.split
  obtain ⟨s4, op3, tr⟩ := tr.split
  obtain ⟨s5, op4, tr⟩ := tr.split
  obtain ⟨s6, op5, tr⟩ := tr.split
  obtain ⟨s7, op6, tr⟩ := tr.split
  obtain ⟨s8, op7, tr⟩ := tr.split
  obtain ⟨s9, op8, tr⟩ := tr.split
  obtain ⟨s10, op9, tr⟩ := tr.split
  obtain ⟨s11, op10, tr⟩ := tr.split
  obtain rfl := tr.done
  obtain ⟨i0,_,fl0,k0,m0⟩ := op0.fast Census.F4011a0P07.row402f01 [] (fun _ => rfl) (fun _ => rfl)
  obtain ⟨test,k1,m1⟩ := op1.fell 5 0x28d3 (by decide +kernel) (by decide) (by decide) op2.pc
  have zf : (StatusFlags.ofRFLAGS s1.RFLAGS).ZF = ((start.regValue .rax &&& start.regValue .rax) == 0) :=
    fl0.2.2.2.1
  rw [SegC.cond5,zf,BitVec.and_self] at test
  refine ⟨by simpa using test, ?_⟩
  intro raw bound word buffer
  obtain ⟨_,ms,activeStart⟩ := op0.machine
  have length := SegC.load_of_word ms activeStart (by decide) (by decide) word (fun _ _ => rfl)
  obtain ⟨i2,wr2,_,k2,m2⟩ := op2.fast Census.F4011a0P07.row402f0a [.rax] (fun _ => rfl) (fun _ => rfl)
  have sp2 := op2.stack (by decide)
  change s3.regValue .rax = memLoad s2.external (s2.regValue .rsp + 0x98) 64 at wr2
  rw [sp2,m1.load,m0.load] at wr2
  have len3 : s3.regValue .rax = BitVec.ofNat 64 raw.size := wr2.trans length
  obtain ⟨_,_,_,k3,m3⟩ := op3.fast Census.F4011a0P07.row402f12 [] (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_,k4,m4⟩ := op4.fell 3 0x28bf (by decide +kernel) (by decide) (by decide) op5.pc
  have base5 : s5.regValue .rbx = 0x44e040 := (k4 .rbx).trans ((k3 .rbx (by decide)).trans
    ((k2 .rbx (by decide)).trans ((k1 .rbx).trans ((k0 .rbx (by decide)).trans base))))
  have len5 : s5.regValue .rax = BitVec.ofNat 64 raw.size := (k4 .rax).trans ((k3 .rax (by decide)).trans len3)
  have sp5 := op5.stack (by decide)
  obtain ⟨wr5,frame5⟩ := op5.store Census.F4011a0P07.row402f1e 0x447a50 (s5.regValue .rbx : BitVec 64)
    (by decide) (fun i => by
      change ([⟨(Operand.mem (s5.regValue .rsp + 0x80) : Operand 64), s5.regValue .rbx⟩] : List Write) = _
      rw [sp5]; rfl)
  have sp6 := op6.stack (by decide)
  obtain ⟨wr6,frame6⟩ := op6.store Census.F4011a0P07.row402f26 0x447a58 (s6.regValue .rax : BitVec 64)
    (by decide) (fun i => by
      change ([⟨(Operand.mem (s6.regValue .rsp + 0x88) : Operand 64), s6.regValue .rax⟩] : List Write) = _
      rw [sp6]; rfl)
  have sp7 := op7.stack (by decide)
  obtain ⟨wr7,frame7⟩ := op7.store Census.F4011a0P07.row402f2e 0x447a60 (0 : BitVec 64)
    (by decide) (fun i => by
      change ([⟨(Operand.mem (s7.regValue .rsp + 0x90) : Operand 64), 0⟩] : List Write) = _
      rw [sp7]; rfl)
  have sp8 := op8.stack (by decide)
  obtain ⟨wr8,frame8⟩ := op8.store Census.F4011a0P07.row402f3a 0x447a68 (0 : BitVec 8)
    (by decide) (fun i => by
      change ([⟨(Operand.mem (s8.regValue .rsp + 0x98) : Operand 8), 0⟩] : List Write) = _
      rw [sp8]; rfl)
  have len6 := (op5.regs Census.F4011a0P07.row402f1e [] (fun _ => rfl) .rax (by decide)).trans len5
  rw [base5] at wr5
  rw [len6] at wr6
  obtain ⟨_,wr9,_,_,m9⟩ := op9.fast Census.F4011a0P07.row402f42 [.rdi] (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_,wr10,_,k10,m10⟩ := op10.fast Census.F4011a0P07.row402f4a [.rsi] (fun _ => rfl) (fun _ => rfl)
  change s10.regValue .rdi = s9.regValue .rsp + 0x140 at wr9
  change s11.regValue .rsi = s10.regValue .rsp + 0x80 at wr10
  rw [op9.stack (by decide)] at wr9
  rw [op10.stack (by decide)] at wr10
  refine ⟨(k10 .rdi (by decide)).trans wr9,wr10,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,machine,sel⟩ := op6.machine
    apply SegC.word_of_load (a := 0x447a50) (n := 0x44e040) machine sel (by decide) (by decide) wr5
    intro j lt
    rw [m10.byte,m9.byte,frame8 _ (by omega),frame7 _ (by omega),frame6 _ (by omega)]
  · obtain ⟨_,machine,sel⟩ := op7.machine
    apply SegC.word_of_load (a := 0x447a58) (n := raw.size) machine sel (by decide) (by decide) wr6
    intro j lt
    rw [m10.byte,m9.byte,frame8 _ (by omega),frame7 _ (by omega)]
  · obtain ⟨_,machine,sel⟩ := op8.machine
    apply SegC.word_of_load (a := 0x447a60) (n := 0) machine sel (by decide) (by decide) wr7
    intro j lt
    rw [m10.byte,m9.byte,frame8 _ (by omega)]
  · obtain ⟨_,machine,sel⟩ := op9.machine
    have byte := SegC.byte_of_load (a := 0x447a68) machine sel (by decide) (by decide)
    rw [wr8] at byte
    exact (m10.byte _).trans ((m9.byte _).trans byte)
  · apply Receive.bytesAt_of_gateBytes m selected
    intro j
    have lt := j.isLt
    rw [m10.byte,m9.byte,frame8 _ (by omega),frame7 _ (by omega),frame6 _ (by omega),
      frame5 _ (by omega),m4.byte,m3.byte,m2.byte,m1.byte,m0.byte]
    exact Receive.gateByte_of_bytesAt buffer j.val j.isLt

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplySetup
