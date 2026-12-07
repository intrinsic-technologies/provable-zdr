import P256.Proofs.EcdhWrapper.Peer.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.LengthCompare
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves
import ProvableZdr.Gate.CryptoBridge.Walk.StackRegisterBlock

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

private abbrev pointer : ScalarLoad := ⟨0x1069c0,5,.sib 12 none 0 (.d8 8),64,12⟩
private abbrev length : ScalarLoad := ⟨0x1069c5,4,.base 15 (.d8 8),64,5⟩
private abbrev tagByte : ScalarLoad := ⟨0x1069db,5,.sib 12 none 0 .none,8,1⟩

set_option maxHeartbeats 1600000 in
/-- Execute the peer descriptor guards and the SEC1 tag-indexed length check. -/
theorem ecdh_peer_guards {h e ret state initial args f g n m tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (obs : ecdhOp.observed e.after args) (base : EcdhAt v tick 0x1069b6 live)
    (path : Advances (returnBoundary initial) tick initial s) (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (frame : MemoryWriteFrame initial s (wrapperRegions ecdhDiffieHellman initial))
    (rip : s.RIP = 0x1069b6) (sp : stackPtr s = stackPtr initial-504) (count : s.regValue .r13 = 2)
    (pointers : s.regValue .r12 = initial.regValue .rdi) (lengths : s.regValue .r15 = initial.regValue .rdx) :
    ∃ address t, Advances (returnBoundary initial) 17 s t ∧ ReadyToStep t ∧ ProgramLoaded t ∧
      t.RIP = 0x106a04 ∧ t.regValue .r12 = address ∧ t.regValue .rbp = BitVec.ofNat 64 args.2.size ∧
      memLoad initial.external (initial.regValue .rdi+8) 64 = address ∧ address ≠ 0 ∧
      (MemoryRegion.mk address.toNat args.2.size).Bounded ∧ (MemoryRegion.mk address.toNat args.2.size).HasBytes t.external args.2 ∧
      t.external = s.external ∧ MemoryWriteFrame initial t (wrapperRegions ecdhDiffieHellman initial) ∧
      AgreesExcept [.reg 0,.reg 1,.reg 5,.reg 12,.flags,.rip] s t ∧ EcdhAt v (tick+17) 0x106a04 := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨pos,addr,t,trace,rt,lt,ipt,ptr,len,orig,nz,bounded,mem,memeq,ft,ag⟩ :=
    Peer.Guards.correct_exact machine.1 machine.2 valid.choose_spec ready loaded frame rip count pointers lengths
  obtain ⟨s2,h2,ip2,di,dx⟩ := pos.descriptors
  obtain ⟨s6,h6,ip6⟩ := pos.nonnull
  obtain ⟨s8,h8,ip8,pt⟩ := pos.tag
  obtain ⟨s13,h13,ip13⟩ := pos.mask
  obtain ⟨s15,h15,ip15,tag⟩ := pos.lookup
  obtain ⟨rptr,rlen,rbuf⟩ := ecdh_input_reads v fp valid obs 1 args.2 rfl
  obtain ⟨size,head⟩ := ecdhUncompressed obs
  have bytes : EcdhRead v (memLoad initial.external (initial.regValue .rdi+8) 64) 1 := by
    change EcdhRead v (memLoad initial.external (initial.regValue .rdi+8) 64) args.2.size at rbuf
    rw [size] at rbuf
    refine ⟨⟨?_,fun j hj => rbuf.1.mem j (by omega)⟩,fun j hj => rbuf.2 j (by omega)⟩
    have low := rbuf.1.low
    omega
  have a0 := base
  have p0 := ecdh_locate v base path rip (depth := 504) sp
  have a1 : EcdhAt v (tick+1) 0x1069ba GuardOp.live := a0.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p1 := RegisterEffect.AtPC.withStack src p0 a1 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a2 : EcdhAt v (tick+2) 0x1069c0 GuardOp.live := a1.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 6 0x32e) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨s2,path.trans h2,ip2⟩
  have p2 := RegisterEffect.AtPC.withStack src p1 a2 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have from2 (reg : BitVec 5) {x : BitVec 64} (hv : s2.GPR[gprIndex reg] = x) {r p k}
      (here : EcdhReach v (tick+2) r p k) : r.GPR[gprIndex reg] = x :=
    (show _root_.Crypto.RawPrefix (returnBoundary initial) initial (tick+2) (fun u => u.GPR[gprIndex reg]=x)
     from ⟨s2,path.trans h2,hv⟩).atState here.rawAdvances.1
  have a3 : EcdhAt v (tick+3) 0x1069c5 GuardOp.live := ecdh_load_at v rc ep call machine valid fp src pointer
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) a2 rptr (fun here => congrArg (· + 8) (from2 12 di here))
  have p3 := RegisterEffect.AtPC.withStack src p2 a3 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a4 : EcdhAt v (tick+4) 0x1069c9 GuardOp.live := ecdh_load_at v rc ep call machine valid fp src length
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) a3 rlen (fun here => congrArg (· + 8)
      (ecdh_keep_register v src a2 a3 15 (fun prev => from2 15 dx prev) rfl (fun _ => of_decide_eq_true rfl) here))
  have p4 := RegisterEffect.AtPC.withStack src p3 a4 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a5 : EcdhAt v (tick+5) 0x1069cc GuardOp.live := a4.guard key v rc ep call machine valid fp src
    (op := .test64 12 12) (GuardOp.register rfl (by trivial) rfl rfl) (fun _ => rfl)
  have p5 := RegisterEffect.AtPC.withStack src p4 a5 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a6 : EcdhAt v (tick+6) 0x1069d2 GuardOp.live := a5.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 6 0x2e7) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨s6,path.trans h6,ip6⟩
  have p6 := RegisterEffect.AtPC.withStack src p5 a6 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a7 : EcdhAt v (tick+7) 0x1069d5 GuardOp.live := a6.guard key v rc ep call machine valid fp src
    (op := .test64 5 5) (GuardOp.register rfl (by trivial) rfl rfl) (fun _ => rfl)
  have p7 := RegisterEffect.AtPC.withStack src p6 a7 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a8 : EcdhAt v (tick+8) 0x1069db GuardOp.live := a7.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 6 0x313) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨s8,path.trans h8,ip8⟩
  have p8 := RegisterEffect.AtPC.withStack src p7 a8 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a9 : EcdhAt v (tick+9) 0x1069e0 GuardOp.live := ecdh_load_at v rc ep call machine valid fp src tagByte
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) a8 bytes (fun here =>
      (BitVec.add_zero _).trans ((show _root_.Crypto.RawPrefix (returnBoundary initial) initial (tick+8)
        (fun r => r.regValue .r12 = memLoad initial.external (initial.regValue .rdi+8) 64)
        from ⟨s8,path.trans h8,pt⟩).atState here.rawAdvances.1))
  have p9 := RegisterEffect.AtPC.withStack src p8 a9 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have a10 : EcdhAt v (tick+10) 0x1069e2 GuardOp.live := a9.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p10 := RegisterEffect.AtPC.withStack src p9 a10 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have shift : RegisterEffect.DeadRow table 0x1069e2 0x1069e4 :=
    RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl
  have p11 := shift.step key v rc ep call machine valid fp src p10
  have a11 : EcdhAt v (tick+11) 0x1069e4 (fun _ => False) := ⟨p11.paired,fun here => (p11.position here).1⟩
  have a12 : EcdhAt v (tick+12) 0x1069e8 GuardOp.live := a11.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have a13 : EcdhAt v (tick+13) 0x1069ee GuardOp.live := a12.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 7) 6 0x300) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨s13,path.trans h13,ip13⟩
  have a14 : EcdhAt v (tick+14) 0x1069f0 GuardOp.live := a13.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have a15 : EcdhAt v (tick+15) 0x1069f6 GuardOp.live := a14.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 6 0x2f8) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨s15,path.trans h15,ip15⟩
  have a16 : EcdhAt v (tick+16) 0x1069fe GuardOp.live := ecdh_length_compare v rc ep call machine valid fp src a15 (fun here =>
    (show _root_.Crypto.RawPrefix (returnBoundary initial) initial (tick+15) (fun r => r.regValue .rcx = 4)
      from ⟨s15,path.trans h15,by rw [head] at tag; exact tag.trans (by decide)⟩).atState here.rawAdvances.1)
  have a17 : EcdhAt v (tick+17) 0x106a04 GuardOp.live := a16.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x2ea) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨t,path.trans trace,ipt⟩
  exact ⟨addr,t,trace,rt,lt,ipt,ptr,len,orig,nz,bounded,mem,memeq,ft,ag,a17⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
