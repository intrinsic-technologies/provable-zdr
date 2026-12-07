import ProvableZdr.Llama2c.RunState.Machine.MessageAccess
namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Llama2c.Calls
set_option maxRecDepth 18000

theorem messageStack {l row H session v m J g w args} (cut : CutState l .state row H)
    (entry : Entry (callerAt l (atPrefix l row) H session))
    (site : Constructor.At (callerAt l (atPrefix l row) H session) 17 v m J g)
    (stack : word w 4=word v 4) (msg : Diagnostic.Message w (Guard.finalStore v m) args) :
    let c : Call := ⟨args,Diagnostic.pushed w (Guard.finalStore v m) 0x4017af⟩
    Window c.mem c.rsp 2208 1144 ∧ 0x419000≤c.rsp.toNat-2208 ∧
      c.rsp.toNat≤AddressSpace.userAddressLimit ∧ 0x419000≤(word w 4-8).toNat := by
  let s := atPrefix l row
  let base := reg s .rsp+8
  let last := Guard.finalStore v m
  intro c
  have slot : StateSlot l row H s := cut.extra
  have mem := site.finalMemory entry
  have full := returnWindow cut mem (fieldBytes entry mem)
  let push := KeptBytes.store last (word w 4-8) (0x4017af : BitVec 64)
  have sp0 : (callAt s).rsp=reg s .rsp := (entryArgs cut.saved).1
  have sp : c.rsp=base+968-1104 := by
    change word args 4=_
    rw [msg.sp,stack,site.sp]
    change (callAt s).rsp-120-8=_
    dsimp only [base]
    rw [sp0]; bv_omega
  have offset : c.rsp.toNat=(base+968).toNat-1104 :=
    (congrArg BitVec.toNat sp).trans (full.window.at_ (k:=1104) (by decide))
  have stackBottom : 0x419000≤(base+968).toNat-32712 := slot.layout.stackBase
  have deep := full.window.low
  have floor : 0x419000≤c.rsp.toNat-2208 := by omega
  have win : Window c.mem c.rsp 2208 1144 := by
    rw [sp]
    exact (((full.window.lower (d:=1104) (by decide)).shrink (below':=2208) (above':=1144) (by decide) (by decide)).of_space push.space)
  have pos : 0x419000≤(word w 4-8).toNat := by
    rw [←msg.sp]; change 0x419000≤c.rsp.toNat;omega
  have top := slot.top
  change (base+968).toNat+56≤AddressSpace.userAddressLimit at top
  exact ⟨win,floor,by omega,pos⟩

end ProvableZdr.Llama2c.RunState.Machine
