import ProvableZdr.Llama2c.Main.Exit.StreamArea
import ProvableZdr.Llama2c.Main.Exit.StdinBranches

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Musl.Stdio Llama2c.Calls

private abbrev seekWrites (rsp : Ptr) : List Range := [(rsp-48,8),(rsp-64,8),(0x4180ac,4)]

private theorem seekRanges {rsp m} (a : StreamArea rsp m) {v : Regs}
    (sp : word v 4 = rsp-32) (fs : word v 53 = 0x418078) :
    errnoWrites ⟨v,m⟩ = seekWrites rsp := by
  change [(word v 4-16,8),(word v 4-32,8),(Musl.errnoSlot m (word v 53),4)] = _
  rw [sp,fs,a.errno,BitVec.sub_sub,BitVec.sub_sub]; rfl

private theorem keepLow {rsp m k p bits} (a : StreamArea rsp m)
    (frame : KeptBytes m k (seekWrites rsp)) (lo : p.toNat+bits/8 ≤ 0x4180ac) :
    memLoad k p bits = memLoad m p bits := by
  have low := a.floor
  have outside : Outside rsp 32712 56 p (bits/8) := ⟨Nat.le_trans lo (by decide),.inl (by omega)⟩
  apply frame.load outside.1
  intro w member
  simp only [seekWrites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact a.window.outApart outside (x:=(rsp-48,8)) ⟨48,by decide,by dsimp; decide,rfl⟩
  · exact a.window.outApart outside (x:=(rsp-64,8)) ⟨64,by decide,by dsimp; decide,rfl⟩
  · exact a.window.injective.apart outside.1 (by decide) (.inl lo)

private theorem keepSlot {rsp m k} (a : StreamArea rsp m) (frame : KeptBytes m k (seekWrites rsp))
    (i : Nat) (hi : i=16 ∨ i=24) :
    memLoad k (rsp-BitVec.ofNat 64 i) 64 = memLoad m (rsp-BitVec.ofNat 64 i) 64 := by
  have lo := a.floor
  apply frame.load (a.window.readAt (k:=i) (n:=8) (by omega) (by omega)).1
  intro w member
  simp only [seekWrites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact a.window.apartAt (k:=i) (k':=48) (by omega) (by decide) (by omega) (by dsimp; decide) (by omega)
  · exact a.window.apartAt (k:=i) (k':=64) (by omega) (by decide) (by omega) (by dsimp; decide) (by omega)
  · apply Apart.symm
    exact a.window.outApart (b:=0x4180ac) (len:=4) ⟨by decide,.inl (by change 0x4180b0 ≤ _; omega)⟩
      (x:=(rsp-BitVec.ofNat 64 i,8)) ⟨i,by omega,by omega,rfl⟩

/-- The errno normalizer writes below the walker's two saved words and into
    TLS. It leaves stdout, stderr, their references and the thread pointer intact. -/
theorem afterSeekError {c : ExitCall} {parent : Call} {m k v} (start : StaticStart c parent)
    (old : OutputMemory parent m) (a : StreamArea c.rsp m)
    (sp : word v 4 = c.rsp-32) (fs : word v 53 = 0x418078)
    (kept : KeptBytes m k (errnoWrites ⟨v,m⟩)) : OutputMemory parent k ∧ StreamArea c.rsp k := by
  rw [seekRanges a sp fs] at kept
  have word_ := (keepLow a kept (p:=0x418078) (bits:=64) (by decide)).trans a.word
  have errno : Musl.errnoSlot k 0x418078 = Musl.errnoSlot m 0x418078 := by
    unfold Musl.errnoSlot; rw [word_,a.word]
  refine ⟨⟨⟨kept.space.trans old.view.space,?_⟩,?_⟩,
    ⟨a.window.of_space kept.space,a.floor,⟨kept.readable a.tls.fsRead,a.tls.fsOut,errno ▸ kept.writable a.tls.errnoWrite,errno ▸ a.tls.errnoOut⟩,word_⟩⟩
  · intro p member low; apply Eq.trans _ (old.view.load p member low)
    rcases List.mem_append.mp member with stack | ext
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at stack
      rcases stack with rfl | rfl
      · rw [start.sp]; exact keepSlot a kept 16 (.inl rfl)
      · have at_ : parent.rsp-8 = c.rsp-24 := by rw [start.sp]; bv_omega
        rw [at_]; exact keepSlot a kept 24 (.inr rfl)
    · change p ∈ ([0x4177c0,0x417108,0x417208,0x417008] : List Ptr) at ext
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ext
      rcases ext with rfl | rfl | rfl | rfl <;> exact keepLow a kept (by decide)
  · intro p which off bits fits width
    apply Eq.trans _ (old.fields p which off bits fits width)
    have low : p.toNat + Musl.Stdio.fileBytes ≤ 0x4180ac := by rcases which with rfl | rfl <;> decide
    have addr := toNat_add_ofNat (Nat.le_trans low (by decide : 0x4180ac ≤ Memory.userLimit)) (by omega : off < Musl.Stdio.fileBytes)
    apply keepLow a kept
    rw [addr]; omega

end ProvableZdr.Llama2c.Main.Exit
