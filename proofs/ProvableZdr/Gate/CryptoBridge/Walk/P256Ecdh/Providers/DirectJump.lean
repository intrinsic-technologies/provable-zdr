import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhProvider
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- A near tail jump takes no flag inputs and preserves a nested caller's stack. -/
theorem jump {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m tick pc disp}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (site : GuardOp.Registered table pc (.branch .jump 5 disp))
    (base : P256At image v tick pc (fun _ => False)) :
    P256At image v (tick+1) (branchTarget pc 5 disp) (fun _ => False) := by
  let key : (operation w).2.image ≠ .aesGcm := fun eq => by simp [image] at eq
  have branch := forWrapper (key := key) image (fun t => GuardOp.Registered t pc (.branch .jump 5 disp)) site
  obtain ⟨row,found,rules,rg,kg,re,ke,safe,len⟩ := branch.row
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have rd := base.paired.2 here
  have ip : k.RIP = pc := cur.fullCPU.rip.symm.trans (base.rip here)
  have projected (a : RamState) (flags : SameFlags (fun _ => False) a k) :
      ProjectedEffects (fun _ => False) a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [re,ke]
    exact AesGcm.DirectBranch.projected .jump _ _ _ (by intro _ h; cases h) flags i
  obtain ⟨t,q,u,owned,a,b⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
    rules safe len rd.ram rd.shadow rd.kernel i (rg ▸ base.rip here) (rg ▸ cur.smallCPU.rip.trans ip)
    (kg ▸ fun _ _ => ip) (projected r rd.flags) (projected p rd.shadowFlags)
    (by rw [re]; intro wr mem; cases mem) (by rw [re]; intro wr mem; cases mem)
  exact ⟨t,q,u,owned,⟨a.ramReady,b.ramReady,a.kernelReady,a.flags,b.flags⟩,
    a.ramHeld.rip.trans (by rw [re]; rfl)⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhProvider
