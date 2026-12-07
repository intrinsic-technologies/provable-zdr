import ProvableZdr.Gate.Proof.Files.Open
import ProvableZdr.Gate.Proof.SegmentLayout
import LinuxUserProofs.Memory.AddressSpace

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Loader LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

private theorem literal_bytes {h s} (layout : Control.ImageLayout h s)
    {space : AddressSpace} (vm : s.external.space? ⟨0⟩ = some space) :
    space.readByte? s.external.backing .read 0x4070ef = some 47 ∧
    space.readByte? s.external.backing .read 0x4070f0 = some 109 ∧
    space.readByte? s.external.backing .read 0x4070f1 = some 0 := by
  let ro : LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
  have segment : ro ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have byte (off : Nat) (inside : off < 0x318) :
      space.readByte? s.external.backing .read (0x407000 + off) =
        some (Qemu.image.byte (0x2a000 + off)) := by
    obtain ⟨_,_,_,sp,_,_,_,_,read⟩ := layout.segment segment (show off < ro.memsz from inside)
    cases Option.some.inj (sp.symm.trans vm)
    exact read (by decide) inside
  exact ⟨(byte 0xef (by decide)).trans (by decide +kernel),
    (byte 0xf0 (by decide)).trans (by decide +kernel),
    (byte 0xf1 (by decide)).trans (by decide +kernel)⟩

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

/-- The creating open reads the absolute, NUL-terminated pathname in the release ELF. -/
theorem create_prepare_model {h s} (layout : Control.ImageLayout h s) {rs : Open.Resources}
    (vm : s.external.space? ⟨0⟩ = some rs.space) :
    Open.prepare s.external rs createRequest = .ready [47,109] := by
  obtain ⟨slash,m,nul⟩ := literal_bytes layout vm
  have copied := copy_model slash m nul
  simp only [Open.prepare, show createRequest.flagsValid = true by decide +kernel,
    show createRequest.hasUnmodeledFlags = false by decide +kernel, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, show createRequest.pathAddress = 0x4070ef from rfl, copied]

theorem create_model_writer {h s d u es c} (layout : Control.ImageLayout h s)
    (task : (s.external.task? pid1).isSome) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2) (path : c.args.arg1 = 0x4070ef)
    (flags : c.args.arg2 = 0x800c1) : ModelWriter ⟨s,d,u,es⟩ := by
  obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp task
  obtain ⟨_,_,_,space,_,vm,_⟩ := layout.source
  obtain ⟨slash,m,nul⟩ := literal_bytes layout vm
  refine ⟨c,call,pid,.inl ⟨nr,by rw [flags]; decide,?_⟩⟩
  change memory s pid1 c.args.arg1.toNat 3 = _
  rw [path]
  change memory s pid1 0x4070ef 3 = _
  have bytes : (space.readPrefix s.external.backing .read 0x4070ef 3).bytes = [47,109,0] := by
    simp [AddressSpace.readPrefix, slash, m, nul, AddressSpace.isUserAddress,
      AddressSpace.userAddressLimit, BackingStore.pageSize]
  simp only [memory, found, layout.taskSpace t found, vm, bind, Option.bind, bytes]
  rfl

set_option maxRecDepth 8192 in
/-- The model checks at most the first machine word containing the terminating
NUL. Every byte of that word lies on the existing ELF rodata page, so the
pathname copy cannot request stack growth or consume a growth answer. -/
theorem check_create_path {h s} (layout : Control.ImageLayout h s) {ctx : Context}
    (kernel : ctx.kernel = s.external) {t sp} (active : s.external.currentTask? = some t)
    (space : t.space = ⟨0⟩) (vm : s.external.space? ⟨0⟩ = some sp) :
    (checkUserString 0x4070ef pathMax).run ctx = .ok ((),ctx) := by
  obtain ⟨slash,name,nul⟩ := literal_bytes layout vm
  have firstBytes (n : Nat) : (sp.readPrefix s.external.backing .read 0x4070ef (n+1+1+1)).bytes =
      47 :: 109 :: 0 :: (sp.readPrefix s.external.backing .read 0x4070f2 n).bytes := by
    simp only [AddressSpace.readPrefix,
      show AddressSpace.isUserAddress 0x4070ef = true by decide,
      show AddressSpace.isUserAddress 0x4070f0 = true by decide,
      show AddressSpace.isUserAddress 0x4070f1 = true by decide,
      show 0x4070ef + 1 = 0x4070f0 from rfl, show 0x4070f0 + 1 = 0x4070f1 from rfl,
      show 0x4070f1 + 1 = 0x4070f2 from rfl, Bool.not_true, Bool.false_eq_true,
      ite_false, slash, name, nul]
  have endAt : (sp.readPrefix s.external.backing .read 0x4070ef pathMax).bytes.idxOf? 0 = some 2 := by
    rw [show pathMax = 4093+1+1+1 from rfl,firstBytes]
    rfl
  have page : sp.mappings.contains (0x4070ef / BackingStore.pageSize) = true := by
    cases m : sp.mappingAt? 0x4070ef with
    | none => simp [AddressSpace.readByte?,AddressSpace.resolve,m] at slash
    | some mapping =>
      apply Std.TreeMap.contains_iff_mem.mpr
      apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
      rw [LinuxUserProofs.Memory.getElem?_mappings]
      change (sp.mappingAt? 0x4070ef).isSome = true
      rw [m]; rfl
  have outcome : StackGrowth.accessOutcome s.external ⟨0⟩ ((s.external.limits? t).getD {})
      .read 0x4070ef 8 = .notStack := by
    unfold StackGrowth.accessOutcome
    rw [vm]
    by_cases short : sp.accessiblePrefix s.external.backing .read 0x4070ef 8 < 8
    · simp only [short,ite_true]
      unfold StackGrowth.outcome
      rw [vm]
      have within : (0x4070ef + sp.accessiblePrefix s.external.backing .read 0x4070ef 8) / BackingStore.pageSize =
        0x4070ef / BackingStore.pageSize := by change (_ / 4096) = 1031; omega
      simp only [within,page,ite_true]
    · simp only [short,ite_false]
  unfold checkUserString
  simp only [StateT.run_bind,StateT.run_get,pure_bind,kernel,active,space,vm,endAt]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  simp only [StateT.run_bind,StateT.run_get,pure_bind,kernel,space,vm,show 8 * (2 / 8 + 1) = 8 from rfl,
    show 8 ≤ pathMax by decide,ite_true,outcome]
  split <;> rfl

end ProvableZdr.Gate.Proof.Files
