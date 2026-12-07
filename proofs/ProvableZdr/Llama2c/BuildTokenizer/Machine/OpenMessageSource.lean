import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessagePacket

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img WriteRequest Llama2c.Calls

set_option maxRecDepth 6000 in
/-- The live diagnostic data starts 120 bytes above the writer's RSP. The
    iovec array and register spills are below it. The second iovec is empty. -/
theorem openMessageSource {p vf : Call} {mid writer t s sp}
    (past : Print.Arrived p true vf) (win : Window mid.store p.rsp 2208 8)
    (flush : Vfprintf.FlushAt vf mid writer) (room : Build.OpenFlush vf mid.store)
    (buffer : base writer=Vfprintf.scratchBuffer vf)
    (packet : Build.OpenWritevFor writer t s (Formats.ascii "couldn't load /t\n"))
    (user : p.rsp.toNat≤AddressSpace.userAddressLimit)
    (selected : writer.mem.currentSpace?=some sp)
    (allocated : ∀ a bp off, Memory.location (Memory.space writer.mem) a=some (bp,off) → bp<writer.mem.backing.nextPage) :
    Source writer sp ∧ Window writer.mem writer.rsp 992 8 := by
  have push : KeptBytes mid.store writer.mem [(Vfprintf.coreSlot vf,8)] :=
    flush.memory ▸ KeptBytes.store _ _ _
  have vsp : vf.rsp=p.rsp-224 := past.child.stack
  have ws : writer.rsp=p.rsp-BitVec.ofNat 64 640 := by
    rw [flush.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [vsp]; bv_omega
  have wn : writer.rsp.toNat=p.rsp.toNat-640 := ws ▸ win.at_ (k:=640) (by decide)
  have w : Window writer.mem writer.rsp 1568 648 :=
    ws ▸ (win.of_space push.space).lower (d:=640) (by decide)
  have low := w.low
  have high := w.high
  have buf : base writer=writer.rsp+120#64 := by
    rw [buffer,flush.sp]; unfold Vfprintf.scratchBuffer Vfprintf.coreSlot; bv_omega
  have bn : (base writer).toNat=writer.rsp.toNat+120 := by
    rw [buf]; exact toNat_add_ofNat high (show 120<648 by decide)
  obtain ⟨_,_,shape,_⟩ := openMessagePacket room flush packet
  obtain ⟨_,_,_,_,_,_,_,count,bytes,_⟩ := packet
  have amount : (buffered writer).toNat=17 := bytes.trans (by decide +kernel)
  have ne : pos writer≠base writer := by intro eq; simp [buffered,eq] at amount
  have count17 : byteCount writer=17 := by unfold byteCount; rw [amount,count]; rfl
  change entries writer=[⟨(base writer).toNat,17⟩,⟨0,0⟩] at shape
  have below := win.low
  refine ⟨⟨selected,allocated,?_,?_,?_,?_,?_⟩,w.shrink (by decide) (by decide)⟩
  · rw [shape]; simp only [iovAddr,ite_eq_right ne,List.length_cons,List.length_nil]
    change (writer.rsp-BitVec.ofNat 64 88).toNat+32≤_
    rw [w.at_ (k:=88) (by decide)]; omega
  · intro v hv; rw [shape] at hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · change (base writer).toNat+17≤_; omega
    · decide
  · intro v hv; rw [shape] at hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · change Readable writer.mem (BitVec.ofNat 64 (base writer).toNat) 17
      rw [Musl.Fmt.Scan.ofNat_toNat64]; apply w.read.sub <;> rw [w.base] <;> omega
    · exact ⟨Nat.zero_le _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  · intro v hv r hr; rw [shape] at hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · obtain ⟨k,limit,len,at_⟩ := slotsIn (below:=112) (above:=8) writer rfl (by decide) (by decide) _ r hr
      have addr := w.at_ (k:=k) (by omega)
      change Apart writer.mem (BitVec.ofNat 64 (base writer).toNat) 17 r.1 r.2
      rw [Musl.Fmt.Scan.ofNat_toNat64]
      apply w.injective.apart (by omega) (by rw [at_,addr]; omega)
      exact .inr (by dsimp only; rw [at_,addr]; omega)
    · exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  · rw [count17]; decide

end ProvableZdr.Llama2c.BuildTokenizer.Machine
