import ProvableZdr.Gate.Proof.Invocation
import ProvableZdr.Gate.Proof.Crypto.Returned
import ProvableZdr.Gate.Proof.Crypto.Slices

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Prelude

/-- At the certified CALL, the selected process and its address space determine
the entry view used by the primitive's SysV adapter. -/
theorem invocationEntry [Machine.Bindings] {im e ret} (c : CertifiedInvocation im e ret)
    (current : e.after.external.current = some pid1) :
    ∃ v : EntryView e.after c.ram, v.watch = c.watch := by
  obtain ⟨obs, ref, _⟩ := c.active c.entry current
  have found := TaskAt.lookup ref.toTaskAt
  have mapped : e.after.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have space : LinuxUserProofs.Memory.space e.after.external = ref.space := by
    simp only [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, current, Option.bind_some, found]
    exact congrArg (fun o : Option AddressSpace => o.getD {}) mapped
  exact ⟨⟨ref.task, ref.space, c.watch, found, mapped, obs.rip, obs.regs, obs.direction, space ▸ obs.bytes⟩, rfl⟩

/-- The word in the gate's observed return slot selects this CALL's own
continuation, even when the trace includes scheduling between CALL and RET. -/
theorem invocationReturn [Machine.Bindings] {im e ret t entry}
    (c : CertifiedInvocation im e ret) (site : CryptoCall im e ret)
    (observed : CallReturned entry e.after t) :
    Nonempty (CallCertificate e.after t c.ram c.watch ret (reg e.before .rsp)) := by
  obtain ⟨_, parent, _, pc, read, bound, interval⟩ := observed
  obtain ⟨v, watch⟩ := invocationEntry c parent.1
  let a := reg e.after .rsp
  have covers : v.Covers ⟨a, 8⟩ := by
    intro i
    rw [watch]
    simpa [a, reg, BitVec.ofNat_add] using c.watchesReturn i.val i.isLt
  have original : wordAt e.after a ret := by
    unfold wordAt bytesAt
    rw [littleBytes_size]
    exact site.saved
  have same := (v.word read covers).2.symm.trans (v.word original covers).2
  have eq : pc = ret := by
    have bits := congrArg BitVec.toNat (Except.ok.inj same)
    have limit : ret < 2^64 := c.returnPC ▸ c.boundary.rip.isLt
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt limit] using bits
  subst pc
  rw [show reg e.after .rsp + 8 = reg e.before .rsp from site.stack] at interval
  refine ⟨⟨interval, c.forms, fun _ => c.live, ?_, fun _ _ => c.entry, ?_, ?_, ?_⟩⟩
  · intro b h
    cases Except.ok.inj (h.symm.trans c.nearReturn)
    exact c.cert
  · intro b r k live atReturn
    apply c.inside live atReturn.1.1
    exact ⟨BitVec.toNat_inj.mp (atReturn.2.1.trans c.returnPC.symm),
      BitVec.toNat_inj.mp (atReturn.2.2.trans (congrArg BitVec.toNat c.returnSP).symm)⟩
  · intro b h
    cases Except.ok.inj (h.symm.trans c.nearReturn)
    exact c.returnPC
  · intro b h
    cases Except.ok.inj (h.symm.trans c.nearReturn)
    exact congrArg BitVec.toNat c.returnSP

/-- Both observations use the identical entry RAM, watch set and real caller PC/SP. -/
theorem invocationViews [Machine.Bindings] {im e ret t entry}
    (c : CertifiedInvocation im e ret) (site : CryptoCall im e ret)
    (observed : CallReturned entry e.after t) :
    ∃ v : EntryView e.after c.ram, Nonempty (CallCertificate e.after t c.ram
      v.watch ret (reg e.before .rsp)) ∧ ∀ region : MemoryRegion,
      im.output e.after = (region.start, region.size) → v.Covers region := by
  obtain ⟨v,watch⟩ := invocationEntry c observed.2.1.1
  refine ⟨v, watch.symm ▸ invocationReturn c site observed, ?_⟩
  intro region out i
  rw [watch]
  simpa only [out] using c.watchesOutput i.val (by rw [out]; exact i.isLt)

end ProvableZdr.Gate.Proof.Crypto
