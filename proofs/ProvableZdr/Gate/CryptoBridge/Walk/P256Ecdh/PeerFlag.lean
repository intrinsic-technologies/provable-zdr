import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import P256.Proofs.EcdhWrapper.Peer.Result.Flag
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

private abbrev tagSlot : ScalarLoad := ⟨0x106b9c,8,.sib 4 none 0 (.d32 168),8,0⟩

private def tagCmp {σ} [PhysicalMemory σ] (s : X86.State σ) : Effect :=
  { rip := 0x106ba4, flags := some (.ofStatusFlags (cmpSpec (memLoad s.external (tagSlot.addr s) 8) 0)) }

private theorem tagProjects {watch r k} (cpu : Ascon.AtCPU watch r k) (i : StepInputs)
    (watched : ∀ j < 1, watch (tagSlot.addr r + BitVec.ofNat 64 j)) :
    ProjectedEffects GuardOp.live r k (tagCmp r) (tagCmp (attemptState k i.bits)) := by
  have addr : tagSlot.addr (attemptState k i.bits) = tagSlot.addr r := tagSlot.addr_eq cpu.regs.symm
  have eq : tagCmp r = tagCmp (attemptState k i.bits) := by
    simp only [tagCmp,addr,cpu.bytes.load (tagSlot.addr r) 8 watched]
  refine ⟨rfl,rfl,fun f _ => ?_⟩
  rw [← eq]
  cases f <;> exact ⟨_,rfl,rfl⟩

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
private theorem tagCompare {tick live}
    (loc : StackPush.Located table (Wrapper.ecdh.writeFootprint (CryptoImage.p256.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live 0x106b9c 504) : EcdhAt v (tick+1) 0x106ba4 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have reg : StackRow.Matched table 0x106b9c (DataLoadPre 0x106b9c tagSlot.addr 1)
      (ForAllInputs (DataLoadPre 0x106b9c tagSlot.addr 1)) tagCmp tagCmp := StackRow.register rfl rfl rfl
  obtain ⟨row,lk,rules,hRaw,hKernel,rawEff,kernEff,free,len⟩ := reg.row
  have base : EcdhAt v tick 0x106b9c live := ⟨loc.paired,fun here => (loc.position here).1⟩
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ip : k.RIP = 0x106b9c := cur.fullCPU.rip.symm.trans (base.rip here)
  have address : tagSlot.addr r = stackPtr initial-336 := by
    change stackPtr r + 168 = _
    rw [(loc.position here).2]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have stack := stackOfValid .ecdh valid
  have bare := stack_sub_readable stack (len := 1) (by decide : 336 ≤ 4104) (by decide)
  have rd : MemReadable r (tagSlot.addr r) 1 := address ▸ readable_of_grow bare (fun a => (here.backed a).1)
  have watch : ∀ j < 1, v.watch (tagSlot.addr r + BitVec.ofNat 64 j) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    have byte : tagSlot.addr r + BitVec.ofNat 64 0 = stackPtr initial-336#64 :=
      (BitVec.add_zero _).trans address
    rw [byte]
    apply ScalarStore.watchFootprint fp src (keyResidentAtCall .ecdh v rc ep call fp)
    · have lo : (stackPtr initial-336#64).toNat + 1 ≤ 2^32 := bare.low
      omega
    · exact stackBytesInside .ecdh v call stack (offset := 336) (bytes := 1) (by decide) (by decide)
        ⟨0,by decide,(BitVec.add_zero _).symm⟩
  have aP : tagSlot.addr p = tagSlot.addr r := tagSlot.addr_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have aK : tagSlot.addr (attemptState k i.bits) = tagSlot.addr r := tagSlot.addr_eq cur.fullCPU.regs.symm
  have sub := (here.rawPermissions fp _ _).1.mp rd
  have low : (tagSlot.addr r).toNat+1 ≤ 2^47 := Nat.le_trans rd.low (by decide)
  have access := AesGcm.read_of_watch cur.fullCPU.bytes _ _ low watch
  have kp : row.guard (attemptState k i.bits) := by
    rw [hKernel]
    intro t pf
    letI := Platform.Profile.bindings t
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel t pf
    letI := dataModel t pf
    exact ⟨ip,aK ▸ low,aK ▸ access⟩
  have ready := base.paired.2 here
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ lk) rules free len
    ready.ram ready.shadow ready.kernel i (hRaw ▸ ⟨cur.fullCPU.rip.trans ip,rd.low,rd.mem⟩)
    (hRaw ▸ ⟨cur.smallCPU.rip.trans ip,aP ▸ sub.low,aP ▸ sub.mem⟩) kp
    (rawEff ▸ kernEff ▸ tagProjects cur.fullCPU i watch) (rawEff ▸ kernEff ▸ tagProjects cur.smallCPU i (aP ▸ watch))
    (by rw [rawEff]; simp [tagCmp]) (by rw [rawEff]; simp [tagCmp])
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,(rawEff ▸ left.ramHeld).rip⟩

include v rc ep call machine valid fp src in
/-- Move the affine validity byte to its tested slot and take the successful branch. -/
theorem ecdh_peer_flag {tick s live} (base : EcdhAt v tick 0x106b85 live)
    (path : Advances (returnBoundary initial) tick initial s) (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome)
    (rip : s.RIP=0x106b85) (rsp : stackPtr s=stackPtr initial-504)
    (tag : s.external[stackPtr initial-56]? = some 1) : EcdhAt v (tick+5) 0x106baa := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨t,five,_,after,_⟩ := Peer.Result.flag raw (outer_boundary raw machine.2 machine.1) ready loaded grow rip rsp tag
  have p0 : StackPush.Located table _ _ _ _ _ _ tick live 0x106b85 504 :=
    ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.RIP = 0x106b85 ∧ stackPtr r = stackPtr initial-504) from ⟨s,path,rip,rsp⟩).atState here.rawAdvances.1⟩
  have p1 := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x106b85,8,.sib 4 none 0 (.d32 448),8,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) p0
    (displacement := 448) (offset := 56) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have w := stack_sub_writable raw.stackAvailable.1 (fun a hit bad => call_stack_avoids raw a hit (.inr bad))
    (offset := 336) (len := 1) (by decide) (by decide) (by decide)
    (by have := Nat.mod_lt (stackPtr initial-336).toNat (by decide : 0<4096); omega)
  have moved := RegisterEffect.AtPC.stackMoveWritable key v rc ep call machine valid fp src
    ⟨0x106b8d,7,.sib 4 none 0 (.d32 168),8,.move (.reg 0)⟩
    ⟨p1.paired,fun here => (p1.position here).1⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl
    (offset := 336) (fun {r p k} here => by
      change stackPtr r + 168 = _
      rw [(p1.position here).2]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl) w (by decide) (by decide)
  have p2 := RegisterEffect.AtPC.withStack src p1 moved ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a3 : EcdhAt v (tick+3) 0x106b9c live := moved.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p3 := RegisterEffect.AtPC.withStack src p2 a3 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a4 := tagCompare v rc ep call machine valid fp src p3
  exact a4.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 4) 6 0x144)
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨t,path.trans five,after⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
