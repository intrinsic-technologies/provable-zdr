import ProvableZdr.Gate.Contracts.CallSetup.PointFrame
import P256.Proofs.Sec1.Model

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser Crypto X86 Prelude P256.Spec.Program.Routines
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Sec1Callers : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401efb →
    PointPrefix .decode h s ∧ PointDescriptors .decode s ∧
      Control.gateByte s 0x4510c0 = some 4

/-- `Sec1Callers` at one history. -/
def Sec1CallersAt (h : List Edge) : Prop := ∀ {s w}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x401efb → PointPrefix .decode h s ∧ PointDescriptors .decode s ∧
      Control.gateByte s 0x4510c0 = some 4

/-- The SEC 1 decode setup at one history, from the caller facts at that history's states. -/
theorem callSetup_sec1Decode_at_of_callers {h} (callers : Sec1CallersAt h) : SetupAt sec1Op h := by
  intro e ret w _ inv sites call ip
  have pc : e.before.RIP.toNat = PointSite.decode.pc := by simpa [sec1Op,PointSite.pc] using sites
  obtain ⟨history,desc,marker⟩ := callers inv (active call) (BitVec.toNat_inj.mp pc)
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,ref,_,_⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have vm : e.before.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  obtain ⟨b,size,read⟩ := observed_bytes pid vm 0x4510c0 65 (by decide) (fun i => by
    have hi := i.isLt
    have user : AddressSpace.isUserAddress (0x4510c0+i.val) = true := decide_eq_true
      (show 0x4510c0+i.val < 2^47-4096 by omega)
    simpa only [Control.gateByte,pid,vm,bind,Option.bind,user,↓reduceIte] using
      m.images.gateBssReadable pid (addr := 0x4510c0+i.val) (by omega) (by omega))
  have first := (observed_read pid vm read ⟨0,by omega⟩).2
  have tag : b.data[0]? = some 4 := by
    have user : AddressSpace.isUserAddress 0x4510c0 = true := by decide
    simp only [Control.gateByte,pid,vm,bind,Option.bind,user,↓reduceIte] at marker
    rw [Array.getElem?_eq_getElem (show 0 < b.data.size by change 0 < b.size; omega)]
    exact first.symm.trans marker
  have regs := history.registers inv call
  have heap := (desc.after m call pc).1
  refine ⟨trivial,⟨b,sec1_observed (point_slice m call pc desc regs ⟨0,by decide⟩ size read) regs.count regs.capacity heap size tag⟩,?_⟩
  intro a obs
  obtain ⟨⟨count,seen,_,_⟩,_,_⟩ := obs
  have bound : 8+publicKeyFromSec1Bytes.outputBytes #[a] ≤ 73 := by
    change 8+resultBytes (P256.Spec.Keys.publicKeyFromSec1 #[a]) ≤ 73
    cases d : P256.Spec.Keys.publicKeyFromSec1 #[a] with
    | none => decide
    | some b => change 8+b.size ≤ 73; rw [P256.Proofs.Sec1.publicKeyFromSec1_result_size d]; decide
  apply point_valid m call pc ip desc regs [a] count seen (by rfl) bound
  intro ok
  obtain ⟨value,eq⟩ := Option.isSome_iff_exists.mp ok
  change 8+resultBytes (P256.Spec.Keys.publicKeyFromSec1 #[a]) = 73
  rw [eq]; change 8+value.size = 73; rw [P256.Proofs.Sec1.publicKeyFromSec1_result_size eq]

theorem callSetup_sec1Decode_of_callers (callers : Sec1Callers) : Setup sec1Op :=
  fun {_} => callSetup_sec1Decode_at_of_callers (fun inv => callers inv)

end ProvableZdr.Gate.Proof.CallSetup
