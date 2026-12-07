import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Stack

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem savedFrame {l ds0 H0 ds s} (f : ReaderFrame l ds0 H0 .mapped ds s)
    (sp : reg s .rsp = readerSp l ds0 - 96)
    (di : reg s .rdi = readerSp l ds0 + 136) (si : reg s .rsi = readerSp l ds0 + 104)
    (dx : reg s .rdx = memLoad s.external (readerSp l ds0 + 104 + 272) 64 + 256) :
    Saved l .weights ds := by
  let p := readerSp l ds0
  obtain ⟨entered,tail,pre,pc,inner,depth,ret,saves⟩ := f.cut0.saved
  obtain ⟨next,eq⟩ := f.prefix_
  have base : reg (atPrefix l entered) .rsp - 968 = p+24 := depth.symm
  obtain ⟨builder,_⟩ := inner
  rw [base] at builder ret saves
  refine ⟨entered,tail++next,by rw [←List.append_assoc,←pre,eq],pc,?_⟩
  dsimp only
  rw [base]
  constructor
  · change (Word _ _ _ _ ∧ Word _ _ _ _) ∧ Word _ _ _ _ ∧ (∃ _ _, _ ∧ _ ∧ _) ∧ _
    rw [f.at_]
    have b8 : p+24-8 = p+16 := by bv_omega
    have b16 : p+24-16 = p+8 := by bv_omega
    have b24 : p+24-24 = p := by bv_omega
    rw [b8,b16] at builder ⊢
    rw [b24]
    refine ⟨⟨preservedWord f 16 (by decide) (by decide) (v:=0x4011f7) builder.1,
      preservedWord f 8 (by decide) (by decide) builder.2⟩,?_,⟨ds0,next,eq.symm,f.here0.1.1,pushes f⟩,?_⟩
    · have zero : readerSp l ds0 + BitVec.ofNat 64 0 = p := BitVec.add_zero _
      have before : Word (atPrefix l ds0) p 8 0x4021c8 := f.here0.1.2.1
      have after := preservedWord f 0 (by decide) (by decide) (v:=0x4021c8) (zero ▸ before)
      rwa [zero] at after
    · intro _
      rw [show p+24+80=p+104 by bv_omega,show p+104+32=p+136 by bv_omega]
      exact ⟨di,si,dx⟩
  · rw [f.at_]
    refine ⟨?_,?_,?_⟩
    · change reg s .rsp + 120 = p+24
      change reg s .rsp = p-96 at sp
      rw [sp]; bv_omega
    · rw [show p+24+968=p+992 by bv_omega] at ret ⊢
      exact preservedWord f 992 (by decide) (by decide) (v:=0x405ef3) ret
    · intro k hk
      have off := (show ∀ k ∈ savedRegisters, 920 ≤ k.2 ∧ k.2 ≤ 960 by decide) k hk
      have addr : p+24+BitVec.ofNat 64 k.2 = p+BitVec.ofNat 64 (24+k.2) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [addr]
      exact preservedWord f (24+k.2) (by omega) (.inr (by omega)) (addr ▸ saves k hk)

end ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
