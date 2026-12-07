import ProvableZdr.Gate.CryptoBridge.Walk.P256Initialized
import P256.Proofs.EcdhWrapper.Prologue
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Input
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

abbrev EcdhReach {e : Edge} {initial} (v : EntryView e.after initial) :=
  KeyReach table (Wrapper.ecdh.writeFootprint (CryptoImage.p256.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after

theorem ecdh_keep_register {e : Edge} {initial f g n m tick pc next before after}
    (v : EntryView e.after initial)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick pc before) (finish : EcdhAt v (tick+1) next after)
    (regNo : BitVec 5) {val : BitVec 64}
    (register : ∀ {r p k}, EcdhReach v tick r p k → r.GPR[gprIndex regNo] = val)
    {row} (found : table.lookup pc.toNat = some row)
    (kept : ∀ s, Component.reg regNo ∉ (row.effect s).components) :
    ∀ {r p k}, EcdhReach v (tick+1) r p k → r.GPR[gprIndex regNo] = val := by
  intro r p k here
  apply here.afterOne src (fun t _ _ => t.GPR[gprIndex regNo] = val) (fun _ h => h)
  intro a q u prev i
  obtain ⟨t, q', u', owned⟩ := finish.paired.1 prev (Nat.lt_succ_self _) i
  obtain ⟨_, _, _, _, cur⟩ := prev.cursor src
  have ip : u.RIP = pc := cur.fullCPU.rip.symm.trans (base.rip prev)
  exact ⟨t, q', u', owned, (owned.keepsRegister cur.fullCPU (ip ▸ found) regNo (kept _)).trans (register prev)⟩

private abbrev pointer : ScalarLoad := ⟨0x106817,3,.base 7 .none,64,0⟩
private abbrev length : ScalarLoad := ⟨0x10681a,3,.base 2 .none,64,5⟩

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
theorem ecdh_load_at {tick live} (x : ScalarLoad) (row : x.Registered table)
    (base : EcdhAt v tick x.pc live) {addr} (input : EcdhRead v addr (x.bits/8))
    (address : ∀ {r p k}, EcdhReach v tick r p k → x.addr r = addr) :
    EcdhAt v (tick+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply base.advance src
  intro r p k here i
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  have read : MemReadable r (x.addr r) (x.bits/8) := by
    rw [address here]
    exact ⟨input.1.low, fun j hj => (here.backed _).1 (input.1.mem j hj)⟩
  have watched : ∀ j < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 j) := address here ▸ input.2
  have ready := base.paired.2 here
  obtain ⟨t,q,u,step,rt,rq,ru,tf,qf,held⟩ := ScalarLoad.reached (w := .ecdh) (by decide) v rc ep call
    machine valid fp src here row (cur.fullCPU.rip.symm.trans (base.rip here)) read watched
    ready.flags ready.shadowFlags ready.ram ready.shadow ready.kernel i
  exact ⟨t,q,u,step,⟨rt,rq,ru,tf,qf⟩,held.rip⟩

include v rc ep call machine valid fp src in
/-- Pair all ten argument checks, retaining the raw guarded state for the scalar copy. -/
theorem ecdh_guard_rows (entry : e.after.RIP.toNat = ecdhOp.entry) (obs : ecdhOp.observed e.after args) :
    ∃ t, Advances (returnBoundary initial) 23 initial t ∧ GuardedEntry initial t args.1 ∧ EcdhAt v 23 0x106830 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have base : EcdhAt v 13 0x106808 := ecdhInitializedRows v rc ep call entry machine valid obs fp src
  obtain ⟨s,path,init⟩ := initialize_exact machine.1 machine.2 valid.choose_spec
  obtain ⟨a,b,u,t,toA,ipA,di,dx,toB,toU,ipU,toT,guarded⟩ :=
    guards_from_initialized machine.1 machine.2 valid.choose_spec init
  have at14 : EcdhAt v 14 0x10680b := base.guard key v rc ep call machine valid fp src
    (op := .test64 6 6) (GuardOp.register rfl (by trivial) rfl rfl) (fun _ => rfl)
  have at15 : EcdhAt v 15 0x106811 := at14.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 6 0x4dd) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨a,path.trans toA,ipA⟩
  have at16 : EcdhAt v 16 0x106814 := at15.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have at17 : EcdhAt v 17 0x106817 := at16.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have preserved (num : BitVec 5) (hv : num = 7 ∨ num = 2) {value} (atA : a.GPR[gprIndex num] = value) :
      ∀ {r p k}, EcdhReach v 17 r p k → r.GPR[gprIndex num] = value := by
    refine fun here => ecdh_keep_register v src at16 at17 num ?_ rfl ?_ here
    · refine fun here => ecdh_keep_register v src at15 at16 num ?_ rfl ?_ here
      · intro r p k here
        exact (show _root_.Crypto.RawPrefix (returnBoundary initial) initial 15
          (fun state => state.GPR[gprIndex num] = value) from ⟨a,path.trans toA,atA⟩).atState here.rawAdvances.1
      · rcases hv with rfl | rfl <;> exact fun _ => of_decide_eq_true rfl
    · rcases hv with rfl | rfl <;> exact fun _ => of_decide_eq_true rfl
  obtain ⟨ptr, len, _⟩ := ecdh_input_reads v fp valid obs 0 args.1 rfl
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at ptr len
  have at18 : EcdhAt v 18 0x10681a := ecdh_load_at v rc ep call machine valid fp src pointer
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at17 ptr (fun here =>
      (BitVec.add_zero _).trans (preserved 7 (.inl rfl) di here))
  have at19 : EcdhAt v 19 0x10681d := ecdh_load_at v rc ep call machine valid fp src length
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at18 len (fun here =>
      (BitVec.add_zero _).trans (ecdh_keep_register v src at17 at18 2 (preserved 2 (.inr rfl) dx)
        rfl (fun _ => of_decide_eq_true rfl) here))
  have at20 : EcdhAt v 20 0x106820 := at19.guard key v rc ep call machine valid fp src
    (op := .test64 0 0) (GuardOp.register rfl (by trivial) rfl rfl) (fun _ => rfl)
  have at21 : EcdhAt v 21 0x106826 := at20.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 6 0x49d) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨u,((path.trans toA).trans toB).trans toU,ipU⟩
  have at22 : EcdhAt v 22 0x10682a := at21.guard key v rc ep call machine valid fp src
    (op := .cmpImm 5 32) (GuardOp.register rfl (by trivial) rfl rfl) (fun _ => rfl)
  have full := (((path.trans toA).trans toB).trans toU).trans toT
  exact ⟨t,full,guarded,at22.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x4be) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨t,full,guarded.rip⟩⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
