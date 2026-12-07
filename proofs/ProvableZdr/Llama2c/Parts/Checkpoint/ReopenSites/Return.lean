import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites.Call

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Img Musl.Stdio Mallocng Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.ReadCheckpoint.CheckpointEntryStages Llama2c.ReadCheckpoint.CheckpointClosure ConfigSites

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

noncomputable abbrev B29 (w : Regs) (k : KernelData) := block 29 (Fn.read_checkpoint.b29 place_read_checkpoint) w k []
noncomputable abbrev mmapThread (w : Regs) (k : KernelData) : Thread KernelData :=
  ⟨"__mmap",0,0,⟨w,Fn.__mmap.b0 place___mmap,k⟩,frames 20 0x4020b6 []⟩

theorem enterMap (v : Regs) (m : KernelData) :
    Thread.enterFn image "__mmap" v m (frames 20 0x4020b6 []) = some (mmapThread v m) := by
  rw [Thread.enterFn_of_func Musl.Mman.func___mmap,Thread.enter_of_func Musl.Mman.func___mmap]; rfl

theorem fdBounds {sp base ptr : Ptr} (stack : base = sp-96)
    (high : base.toNat+488 ≤ Memory.userLimit) (fd : ptr = base+464) (d : Nat) : InDest sp ptr 4 d := by
  right
  have addr (i : Nat) (hi : i ≤ 488) : (base+BitVec.ofNat 64 i).toNat = base.toNat+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    unfold Memory.userLimit at high
    rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  rw [show sp+104 = base+200 by rw [stack]; bv_omega,show sp+392 = base+488 by rw [stack]; bv_omega,fd]
  change (base+BitVec.ofNat 64 200).toNat ≤ (base+BitVec.ofNat 64 464).toNat ∧
    (base+BitVec.ofNat 64 464).toNat+4 ≤ (base+BitVec.ofNat 64 488).toNat
  rw [addr 200 (by decide),addr 464 (by decide),addr 488 (by decide)]
  omega

theorem storeRetime {n : Nat} {a : Ptr} {v : BitVec n} {m k} (h : TimersExpired (memStore m a v) k) :
    ∃ u, TimersExpired m u ∧ k = memStore u a v := by
  generalize heq : memStore m a v = m0 at h
  induction h generalizing m with
  | refl => exact ⟨m,.refl _,heq.symm⟩
  | @expire src next f opened st dl tm hit target armed _ ih =>
    subst src
    have same : (memStore m a v).openFiles = m.openFiles := by
      obtain ⟨_,eqn⟩ := (KeptBytes.store m a v).eq; rw [eqn]
    rw [same] at hit
    obtain ⟨u,h',eqn⟩ := ih (m:=expiredKernel m f st dl tm) (memStore_expiredKernel ..)
    exact ⟨u,.expire tm hit target armed h',eqn⟩

section
variable {l ds0 H0 c ds x} (h : OpenAt l ds0 H0 c ds x)
variable {o rs now y} (r : ReturnedAt (c:=c) (l:=l) (ds0:=ds0) (H0:=H0) o rs now y)

include h in
theorem OpenAt.ctrl : ConfigSites.ctrl c.args := by
  have ctrl := h.actual.control
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture] at ctrl
  have eqn := ((running_relation h.actual.agrees h.actual.running).boundary.at_knows 39 39
    (by change (39,39) ∈ entryMap (Fn.open_.live 0); decide +kernel)).2
  exact (congrArg (fun v : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (v.get 32)) eqn).trans ctrl

include h r in
theorem OpenAt.fd : word o.values 15 = c.rsp+464 :=
  (congrArg (Value.get 64) ((h.returned r.post).saved 15 (by decide))).trans h.raw.fd

include h in
theorem OpenAt.low : 0x4180ac ≤ c.rsp.toNat := by
  have floor := h.actual.frame.statics.floor
  rw [show c.rsp = _ from h.regs.rsp]
  change _ ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat
  rw [rsp_sub_toNat (by omega)]; omega

include h r in
theorem failHandoff (rules : LocalRules) {w dest z m}
    (bad : (word o.values 0).setWidth 32 = 0xffffffff) (keep : RegistersKeptBut [8,19] o.values w)
    (vm : AtPrefixVM l now dest z (B29 w m))
    (time : TimersExpired (memStore o.store (word o.values 15) (0xffffffff : BitVec 32)) m) :
    diagnostic 29 l dest ∧ diagnosticAt 29 l dest z (B29 w m) := by
  have ret := h.returned r.post
  have fd := h.fd r
  have fr := r.fail bad
  have high := h.raw.frame.window.high
  have bytes := KeptBytes.store o.store (word o.values 15) (0xffffffff : BitVec 32)
  have next := frameAfterWalk rules fr r.run r.agrees rfl vm rfl bytes time (by
    intro q hr; obtain rfl := List.mem_singleton.mp hr
    exact fdBounds h.regs.rsp high fd 4096)
  obtain ⟨_,_,_,_,ag,run,only,_⟩ := vm
  have mem : m = z.machine.external := (running_relation ag run).store
  have inj := AllInjective.of_space ret.space h.raw.frame.window.injective
  have fdNat := (congrArg BitVec.toNat fd).trans (h.raw.frame.addr (i:=464) (by decide))
  have final := ((returnView h ret).trans (storeView bytes inj h.low high
    (fun q hr => List.mem_singleton.mp hr ▸ Or.inr ⟨fdNat,rfl⟩))).trans (timerView time)
  have shut := final.shutdown (h.mem.symm ▸ h.actual.reads) (h.mem.symm ▸ h.actual.tidWord)
  have saved (i : Fin Reg.count) (ok : i ∈ Musl.calleeSaved) (skip : i.val ∉ [8,19]) :=
    (keep.get i.val i.isLt skip).trans (ret.saved i ok)
  have stack : word w 4 = readerSp l ds0 - 88 := by
    rw [show word w 4 = word o.values 4 from congrArg (Value.get 64) (keep.get 4 (by decide) (by decide)),ret.rsp,
      show c.rsp = _ from h.regs.rsp]; bv_omega
  have fs := (congrArg (Value.get 64) (saved 53 (by decide) (by decide))).trans h.raw.fs
  have df := (congrArg (Value.get 1) (saved 22 (by decide) (by decide))).trans h.layout_.2.2.2.2.2.2.1
  refine ⟨⟨ds0,H0,.closed,w,m,_,z,.reopen,⟨next,ag,run,only,?_,mem ▸ shut.1,mem ▸ shut.2⟩,stack,fs,df⟩,
    ⟨ds0,H0,.closed,w,m,_,rfl,.b29 ⟨stack,fs⟩ df,next,ag,run,only⟩⟩
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
  have eqn := ((running_relation ag run).boundary.at_knows 39 39
    (by change (39,39) ∈ entryMap (Fn.read_checkpoint.live 29); decide +kernel)).2
  exact (congrArg (fun v : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (v.get 32))
    (eqn.symm.trans (saved 39 (by decide) (by decide)))).trans h.ctrl

end
end ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
