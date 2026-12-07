import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import P256.Proofs.Sec1.Decode.Header.Length

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.Program P256.Proofs.Sec1.Decode
attribute [local instance] bodyBindings

private abbrev lengthWord : ScalarLoad := ⟨0x10e514,8,.abs (some 1) 3 0x202b40,64,2⟩

private theorem row : StackRow.Matched table 0x10e514 (DataLoadPre 0x10e514 lengthWord.addr 8)
    (ForAllInputs (DataLoadPre 0x10e514 lengthWord.addr 8))
    (cmpR64M64Effect 0x10e514 2 (.abs (some 1) 3 0x202b40)) (cmpR64M64Effect 0x10e514 2 (.abs (some 1) 3 0x202b40)) :=
  StackRow.register rfl rfl rfl

set_option maxRecDepth 4096 in
/-- The length check loads the tag-04 entry from the decoder's read-only table. -/
theorem compareLength {h e ret state initial input f g n m tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial)
    (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : Sec1At v tick 0x10e514 live) (path : Advances (returnBoundary initial) tick initial s)
    (cx : s.regValue .rcx = 4) : Sec1At v (tick+1) 0x10e51c := by
  apply base.advance src
  intro r p k here i
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
  subst r
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have rd := base.paired.2 here
  have pos : k.RIP = 0x10e514 := cur.fullCPU.rip.symm.trans (base.rip here)
  obtain ⟨row,found,rules,rg,kg,re,ke,free,len⟩ := row.row
  have addr : lengthWord.addr s = 0x202b60 := by change (s.regValue .rcx <<< 3) + 0x202b40 = _; rw [cx]; rfl
  have linked : ∀ i : Fin 8, P256.Spec.Program.Extracted.programSections.fetchByte (0x202b60 + BitVec.ofNat 64 i.val) =
      some (storedByte (65#64) i.val) := by decide +kernel
  have init : MemReadable initial 0x202b60 8 := ⟨by decide,fun j hj => by
    rw [valid.choose_spec.programLoaded _ _ (linked ⟨j,hj⟩)]
    rfl⟩
  have read : MemReadable s (lengthWord.addr s) 8 := addr ▸ readable_of_grow init (fun a => (here.backed a).1)
  have watched (j : Nat) (hj : j < 8) : v.watch (lengthWord.addr s + BitVec.ofNat 64 j) := by
    rw [addr]
    have short : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    apply fp.ram
    · rw [BitVec.toNat_add_of_lt (by rw [short]; change 0x202b60+j < _; omega),short]; change 0x202b60+j < _; omega
    · right
      rw [BitVec.toNat_add_of_lt (by rw [short]; change 0x202b60+j < _; omega),short]; change _ ≤ 0x202b60+j; omega
    · exact init.mem j hj
  have sp := lengthWord.addr_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have kp : lengthWord.addr (attemptState k i.bits) = lengthWord.addr s := lengthWord.addr_eq cur.fullCPU.regs.symm
  obtain ⟨sub,low,access,_,_⟩ := StackRow.readWord fp here cur.fullCPU cur.smallCPU read watched
  have guard : row.guard (attemptState k i.bits) := by
    rw [kg]
    intro t pf
    letI := Platform.Profile.bindings t
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel t pf
    letI := dataModel t pf
    refine ⟨pos,?_,?_⟩
    · change (lengthWord.addr (attemptState k i.bits)).toNat + 8 ≤ 2^47
      rw [kp]; exact low
    · change Accessible .Memory_Read k.external (lengthWord.addr (attemptState k i.bits)) 8
      rw [kp]; exact access
  have projected {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (flags : SameFlags live a k)
      (watch : ∀ j < 8, v.watch (lengthWord.addr a + BitVec.ofNat 64 j)) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    apply RegisterEffect.project (action := .write (fun _ => True)) flags i
    · rw [re,ke]
      have address : lengthWord.addr (attemptState k i.bits) = lengthWord.addr a := lengthWord.addr_eq cpu.regs.symm
      have word := cpu.bytes.load (lengthWord.addr a) 64 watch
      have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
      change ({rip := _,flags := some (.ofStatusFlags (cmpSpec (a.GPR[gprIndex 2]) (memLoad a.external (lengthWord.addr a) 64)))} : Effect) =
        {rip := _,flags := some (.ofStatusFlags (cmpSpec ((attemptState k i.bits).GPR[gprIndex 2]) (memLoad k.external (lengthWord.addr (attemptState k i.bits)) 64)))}
      rw [address,word,regs]
    · rw [re]; exact ⟨_,rfl,fun f _ => by cases f <;> rfl⟩
    · exact fun _ _ => trivial
  have watchP : ∀ j < 8, v.watch (lengthWord.addr p + BitVec.ofNat 64 j) := by rw [sp]; exact watched
  have smallGuard : row.ramGuard p := by
    rw [rg]
    refine ⟨cur.smallCPU.rip.trans pos,?_⟩
    rw [sp]
    exact ⟨sub.low,sub.mem⟩
  have bigGuard : row.ramGuard s := by
    rw [rg]
    exact ⟨base.rip here,read.low,read.mem⟩
  obtain ⟨t,q,u,own,left,right⟩ := here.ordinaryRow (w := .sec1) (by decide) v rc ep call machine valid fp src (pos ▸ found)
    rules free len rd.ram rd.shadow rd.kernel i bigGuard
    smallGuard guard (projected cur.fullCPU rd.flags watched)
    (projected cur.smallCPU rd.shadowFlags watchP) (by rw [re]; simp [cmpR64M64Effect])
    (by rw [re]; simp [cmpR64M64Effect])
  exact ⟨t,q,u,own,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    left.ramHeld.rip.trans (by rw [re]; rfl)⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
