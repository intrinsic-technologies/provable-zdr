import ProvableZdr.Gate.Contracts.Cleanup.Open
import ProvableZdr.Gate.Proof.SegmentLayout

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Loader LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

private theorem copy_model {sp : AddressSpace} {back : BackingStore}
    (slash : sp.readByte? back .read 0x4070ef = some 47)
    (name : sp.readByte? back .read 0x4070f0 = some 109)
    (nul : sp.readByte? back .read 0x4070f1 = some 0) :
    copyPath sp back 0x4070ef = .copied [47,109] := by
  have walk {f : Nat → Nat → List UInt8 → CopyStringResult}
      (next : ∀ n i acc, f (n+1) i acc =
        (if !AddressSpace.isUserAddress (0x4070ef+i) then .error .badAddress else
         match sp.readByte? back .read (0x4070ef+i) with
         | none => .error .badAddress
         | some b => if b = 0 then .copied acc.reverse else f n (i+1) (b::acc))) :
      f pathMax 0 [] = .copied [47,109] := by
    change f (4095+1) 0 [] = _
    rw [next]
    simp only [show AddressSpace.isUserAddress (0x4070ef+0) = true by decide, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero,slash]
    change f (4094+1) 1 [47] = _
    rw [next]
    simp only [show AddressSpace.isUserAddress (0x4070ef+1) = true by decide, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, name]
    change f (4093+1) 2 [109,47] = _
    rw [next]
    simp only [show AddressSpace.isUserAddress (0x4070ef+2) = true by decide, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, nul]
    rfl
  have copied : copyString sp back 0x4070ef pathMax = .copied [47,109] := by
    unfold copyString
    apply walk
    intros; rfl
  simp [copyPath,copied]

private theorem model_path_bytes {h s} (layout : Control.ImageLayout h s)
    {sp : AddressSpace} (space : s.external.space? ⟨0⟩ = some sp) :
    sp.readByte? s.external.backing .read 0x4070ef = some 47 ∧
    sp.readByte? s.external.backing .read 0x4070f0 = some 109 ∧
    sp.readByte? s.external.backing .read 0x4070f1 = some 0 := by
  let ro : LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
  have member : ro ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have byte (off : Nat) (bound : off < 0x318) :
      sp.readByte? s.external.backing .read (0x407000+off) =
        some (Qemu.image.byte (0x2a000+off)) := by
    obtain ⟨_,_,_,vm,_,_,_,_,read⟩ := layout.segment member (show off < ro.memsz from bound)
    cases Option.some.inj (vm.symm.trans space)
    exact read (by decide) bound
  have slash := byte 0xef (by decide)
  have name := byte 0xf0 (by decide)
  have nul := byte 0xf1 (by decide)
  exact ⟨slash.trans (by decide +kernel : some (Qemu.image.byte (0x2a000+0xef)) = some 47),
    name.trans (by decide +kernel : some (Qemu.image.byte (0x2a000+0xf0)) = some 109),
    nul.trans (by decide +kernel : some (Qemu.image.byte (0x2a000+0xf1)) = some 0)⟩

/-- The truncating open reads the exact NUL-terminated path from the release's
immutable rodata at the reached endpoint, including after a child has run. -/
theorem truncate_prepare_model {h s} (layout : Control.ImageLayout h s)
    {rs : Open.Resources} (space : s.external.space? ⟨0⟩ = some rs.space) :
    Open.prepare s.external rs truncateRequest = .ready [47,109] := by
  obtain ⟨slash,name,nul⟩ := model_path_bytes layout space
  have literal := copy_model slash name nul
  simp only [Open.prepare,show truncateRequest.flagsValid = true by decide +kernel,
    show truncateRequest.hasUnmodeledFlags = false by decide +kernel,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,truncate_request_flags.1,literal]

/-- The bytes observed by the cleanup monitor in PID 1's own address space. -/
theorem truncate_path_memory {h s} (layout : Control.ImageLayout h s)
    (task : (s.external.task? pid1).isSome) :
    memory s pid1 0x4070ef 3 = some ("/m".toUTF8.push 0) := by
  obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp task
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  obtain ⟨slash,name,nul⟩ := model_path_bytes layout vm
  have bytes : (sp.readPrefix s.external.backing .read 0x4070ef 3).bytes = [47,109,0] := by
    simp [AddressSpace.readPrefix,slash,name,nul,AddressSpace.isUserAddress,AddressSpace.userAddressLimit,BackingStore.pageSize]
  simp only [memory,found,layout.taskSpace t found,vm,bind,Option.bind,bytes]
  rfl

end ProvableZdr.Gate.Proof.Cleanup
