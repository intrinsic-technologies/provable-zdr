import ProvableZdr.Llama2c.Main.Exit.StreamArea
import ProvableZdr.Llama2c.Main.Exit.WriteAfter
import ProvableZdr.Llama2c.Musl.Stdio.WriteSource

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Musl.Stdio Exit.History Llama2c.Calls StackWords

set_option maxRecDepth 22000

/-- The ordinary writer entered directly or below the winsize probe has a
    local stack window and its original FS/errno cells. -/
structure WriterRoom (c : Call) : Prop where
  window : Window c.mem c.rsp 992 8
  floor : 0x419000 ≤ c.rsp.toNat-992
  tls : Tls c.mem (word c.args 53) c.rsp 992 8

theorem writerRoom {c : Call} {rsp depth} (area : StreamArea rsp c.mem)
    (sp : c.rsp = rsp-BitVec.ofNat 64 depth) (shallow : depth ≤ 80) (fs : word c.args 53 = 0x418078) :
    WriterRoom c := by
  have nat := area.window.at_ (k:=depth) (by omega)
  have w := (area.window.lower (d:=depth) (by omega)).shrink (by omega : 992 ≤ 32712-depth) (by omega : 8 ≤ 56+depth)
  rw [←sp] at w nat
  have floor : 0x419000 ≤ c.rsp.toNat-992 := by have := area.floor; omega
  refine ⟨w,floor,?_⟩
  rw [fs]
  exact ⟨area.tls.fsRead,⟨by decide,.inl (Nat.le_trans (by decide) floor)⟩,
    area.tls.errnoWrite,by rw [area.errno]; exact ⟨by decide,.inl (Nat.le_trans (by decide) floor)⟩⟩

theorem WriterRoom.input {c : Call} (g : WriterRoom c) (file : WriteRequest.file c = Musl.Stdio.stdout)
    (f : FileRep c.mem (WriteRequest.file c) .stdout) : WriteRequest.Input c 1 := by
  refine WriteRequest.Input.of_file f ⟨f.readable,f.writable,fun a b _ _ => g.window.injective a b trivial trivial⟩
    (g.window.room c rfl rfl (by decide) (by decide)) ?_ (.inl rfl)
  intro i; rw [file]
  exact (g.window.outApart (x:=(slot c i,8)) (b:=Musl.Stdio.stdout) (len:=232)
    ⟨by decide,.inl (Nat.le_trans (by decide) g.floor)⟩ ⟨8*i.val,by have := i.isLt; omega,by dsimp; omega,rfl⟩).symm

theorem WriterRoom.scratch {c : Call} (g : WriterRoom c) : WriteRequest.Scratch c := by
  have frame := WriteRequest.frame c
  have w := g.window.of_space frame.space
  have tls := g.tls.kept g.window frame (slotsIn c rfl (by decide) (by decide) _)
  have addr : WriteRequest.linkSlot c=c.rsp-112 := by unfold WriteRequest.linkSlot; bv_omega
  refine ⟨fun u sp fs => syscallRetOk w tls (k:=112) (by decide) (by decide) u (sp.trans addr) fs,tls.fsRead,?_,?_⟩
  · rw [addr]; exact w.outApart (x:=(c.rsp-112,8)) tls.fsOut ⟨112,by decide,by dsimp; decide,rfl⟩
  · intro i used r hr
    have hi : i.val ≤ 12 := by rcases used with h | rfl | rfl <;> first | omega | decide
    simp only [WriteRequest.errnoRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [addr]; exact w.apartAt (k:=8*i.val) (k':=112) (by omega) (by decide) (by omega) (by dsimp; decide) (by omega)
    · rw [addr,BitVec.sub_sub]; exact w.apartAt (k:=8*i.val) (k':=128) (by omega) (by decide) (by omega) (by dsimp; decide) (by omega)
    · rw [addr,BitVec.sub_sub]; exact w.apartAt (k:=8*i.val) (k':=144) (by omega) (by decide) (by omega) (by dsimp; decide) (by omega)
    · exact (w.outApart (x:=(slot c i,8)) tls.errnoOut ⟨8*i.val,by omega,by dsimp; omega,rfl⟩).symm

/-- The buffer part of stdout's physical writev lies in the static output
    buffer; the caller part is the empty iovec passed by close_file. -/
theorem WriterRoom.source {c : Call} {sp} (g : WriterRoom c) (selected : c.mem.currentSpace?=some sp)
    (allocated : ∀ x p off, Memory.location (Memory.space c.mem) x=some (p,off) → p<c.mem.backing.nextPage)
    (upper : c.rsp.toNat ≤ AddressSpace.userAddressLimit)
    (f : FileRep c.mem (WriteRequest.file c) .stdout)
    (null : WriteRequest.bytes c = 0) (zero : WriteRequest.count c = 0)
    (dirty : WriteRequest.pos c ≠ WriteRequest.base c) : WriteRequest.Source c sp := by
  have bounds : 0x417c08 ≤ (WriteRequest.base c).toNat ∧ (WriteRequest.base c).toNat ≤ (WriteRequest.pos c).toNat ∧ (WriteRequest.pos c).toNat ≤ 0x417c08+1024 := by
      rcases f.writeBounds with ⟨lo,hi,_⟩ | ⟨lo,order,upper,cap⟩
      · exact (dirty (hi.trans lo.symm)).elim
      · exact ⟨lo,order,Nat.le_trans upper cap⟩
  have size : (WriteRequest.buffered c).toNat = (WriteRequest.pos c).toNat-(WriteRequest.base c).toNat :=
    BitVec.toNat_sub_of_le bounds.2.1
  have within : (WriteRequest.base c).toNat+(WriteRequest.buffered c).toNat ≤ 0x417c08+1024 := by omega
  have entries : WriteRequest.entries c=[WriteRequest.bufferVec c,⟨0,0⟩] := by
    simp only [WriteRequest.entries,ite_eq_right dirty,WriteRequest.callerVec,null,zero]; rfl
  refine ⟨selected,allocated,?_,?_,?_,?_,?_⟩
  · rw [entries]; simp only [WriteRequest.iovAddr,ite_eq_right dirty,List.length_cons,List.length_nil]
    change (c.rsp-88).toNat+32 ≤ _
    have at_ : (c.rsp-88).toNat = c.rsp.toNat-88 := g.window.at_ (k:=88) (by decide)
    have := g.window.low; omega
  · intro v member; rw [entries] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact Nat.le_trans within (by decide)
    · decide
  · intro v member; rw [entries] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · change Readable c.mem (BitVec.ofNat 64 (WriteRequest.base c).toNat) _
      rw [BitVec.ofNat_toNat]
      exact f.bufRead.sub bounds.1 within
    · exact ⟨by decide,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · intro v member r spill; rw [entries] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    have inside := slotsIn c rfl (by decide : 8*14≤992) (by decide : 8≤8) _ r spill
    rcases member with rfl | rfl
    · change Apart c.mem (BitVec.ofNat 64 (WriteRequest.base c).toNat) _ _ _
      rw [BitVec.ofNat_toNat]
      exact g.window.outApart ⟨Nat.le_trans within (by decide),.inl (Nat.le_trans within (Nat.le_trans (by decide) g.floor))⟩ inside
    · exact g.window.outApart (b:=0) (len:=0) ⟨by decide,.inl (Nat.zero_le _)⟩ inside
  · rw [WriteRequest.byteCount,zero]; change (WriteRequest.buffered c).toNat+0 ≤ _
    exact Nat.le_trans (by omega : (WriteRequest.buffered c).toNat+0 ≤ 1024) (by decide)

end ProvableZdr.Llama2c.Main.Exit
