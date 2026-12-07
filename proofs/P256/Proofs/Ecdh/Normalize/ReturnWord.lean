import P256.Proofs.Ecdh.Normalize.Return

set_option autoImplicit false
namespace P256.Proofs.Ecdh.Normalize.Return
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

private structure Position [Bindings] (s origin t : RamState) (pc : BitVec 64) (depth : Nat) : Prop where
  rip : t.RIP = pc
  rsp : stackPtr t = stackPtr s-BitVec.ofNat 64 depth
  ready : ReadyToStep t
  memory : t.external = origin.external

private theorem pop [Bindings] {s origin t : RamState} {boundary : ReturnBoundary} {off len depth : Nat} {dst : BitVec 4}
    (pre : CalleePre s boundary 0x100000 32 32 3464) (frame : FrameState s origin 32 3464 48)
    (pos : Position s origin t (Extracted.textAddress+BitVec.ofNat 64 off) (depth+8))
    (reg : dst.setWidth 5 ≠ 4) (size : (encodePopR64 dst).length = len)
    (code : Extracted.textBytes.toListFrom off len = encodePopR64 dst)
    (bound : off+len < 118431) (slot : depth+8 ≤ 48) :
    ∃ u, Advances boundary 1 t u ∧ Position s origin u (Extracted.textAddress+BitVec.ofNat 64 (off+len)) depth := by
  have word : MemReadable t (stackPtr t) 8 := by
    rw [pos.rsp]
    exact (readable_of_grow (stack_sub_readable pre.stack (offset := depth+8) (len := 8) (by omega) (by omega)) frame.allocated).of_external_eq pos.memory
  have next : Extracted.textAddress+BitVec.ofNat 64 off+BitVec.ofNat 64 (encodePopR64 dst).length =
      Extracted.textAddress+BitVec.ofNat 64 (off+len) := by rw [size,BitVec.ofNat_add,BitVec.add_assoc]
  obtain ⟨u,run,ready,effect⟩ := (pop_register_effect_step (Extracted.textAddress+BitVec.ofNat 64 off) dst reg).advances
    pos.ready (programText_slice ((programLoaded_codeIn frame.loaded).of_external_eq pos.memory) off (encodePopR64 dst)
      (by rw [size]; omega) (by rwa [size])) ⟨pos.rip,word⟩ (by
      change Extracted.textAddress+BitVec.ofNat 64 off+BitVec.ofNat 64 (encodePopR64 dst).length ≠ boundary.rip
      rw [next]
      exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset _ bound))
  refine ⟨u,run,effect.rip.trans next,?_,ready,(effect.agrees.external (by simp [Component.Covers])).trans pos.memory⟩
  have sp : stackPtr u = stackPtr t + 8 := effect.writes.2
  rw [sp,pos.rsp,BitVec.ofNat_add,←BitVec.sub_sub]
  exact BitVec.sub_add_cancel _ (8 : BitVec 64)

/-- The six POPs leave the saved nested return word at the top of the original DH stack. -/
theorem restore_word [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : FrameState s t 32 3464 48) (rip : t.RIP = 0x100574) :
    ∃ u, Advances boundary 6 t u ∧ u.RIP = 0x10057e ∧ stackTop u = (returnBoundary s).rip := by
  have p0 : Position s t t 0x100574 48 := ⟨rip,state.rsp,readyToStep state.machine state.bindingsSupported,rfl⟩
  obtain ⟨a,ra,pa⟩ := pop (off := 0x574) (len := 1) (depth := 40) (dst := 3) pre state p0
    (by decide) rfl (by decide +kernel) (by decide) (by decide)
  obtain ⟨b,rb,pb⟩ := pop (off := 0x575) (len := 2) (depth := 32) (dst := 12) pre state pa
    (by decide) rfl (by decide +kernel) (by decide) (by decide)
  obtain ⟨c,rc,pc⟩ := pop (off := 0x577) (len := 2) (depth := 24) (dst := 13) pre state pb
    (by decide) rfl (by decide +kernel) (by decide) (by decide)
  obtain ⟨d,rd,pd⟩ := pop (off := 0x579) (len := 2) (depth := 16) (dst := 14) pre state pc
    (by decide) rfl (by decide +kernel) (by decide) (by decide)
  obtain ⟨e,re,pe⟩ := pop (off := 0x57b) (len := 2) (depth := 8) (dst := 15) pre state pd
    (by decide) rfl (by decide +kernel) (by decide) (by decide)
  obtain ⟨u,ru,pu⟩ := pop (off := 0x57d) (len := 1) (depth := 0) (dst := 5) pre state pe
    (by decide) rfl (by decide +kernel) (by decide) (by decide)
  refine ⟨u,((((ra.trans rb).trans rc).trans rd).trans re).trans ru,pu.rip,?_⟩
  change memLoad u.external (stackPtr u) 64 = _
  have sp : stackPtr u = stackPtr s := by simpa using pu.rsp
  rw [pu.memory,sp]
  exact state.returnAddress

end P256.Proofs.Ecdh.Normalize.Return
