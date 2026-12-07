import ProvableZdr.Llama2c.Musl.Fn.ExitHistory
import ProvableZdr.Llama2c.Musl.Fn.FiniArray.Run

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img

noncomputable abbrev lockAddr := (ExitSyms.of place_exit).lock
noncomputable def writes (c : ExitCall) : List Range :=
  [(c.rsp-64,64),(lockAddr,4),(Crt.Dtor.completed,1)]

/-- Before and between the shutdown hooks only this stack window, the
    acquired exit lock and the destructor's one-byte flag may change. -/
structure View (c : ExitCall) (w : Regs) (m : KernelData) : Prop where
  sp : word w 4=c.rsp-8
  frame : KeptBytes c.mem m (writes c)

abbrev StackLow (c : ExitCall) := 64≤c.rsp.toNat ∧ c.rsp.toNat≤Memory.userLimit

theorem lowOfWindow {c : ExitCall} {n : Nat} (enough : 64≤n) (size : n<Memory.userLimit)
    (rd : Readable c.mem (c.rsp-BitVec.ofNat 64 n) n) : StackLow c := by
  have low := rd.1
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat] at low
  unfold StackLow
  unfold Memory.userLimit at *
  have bits := c.rsp.isLt
  rw [Nat.mod_eq_of_lt (show n<2^64 by omega)] at low
  constructor <;> omega

private theorem address {c : ExitCall} (low : StackLow c) {off : Nat} (inside : off≤64) :
    (c.rsp-BitVec.ofNat 64 off).toNat=c.rsp.toNat-off := by
  obtain ⟨lower,_⟩ := low
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off<2^64 by omega)]
  have bits := c.rsp.isLt
  omega

private abbrev InWrites (c : ExitCall) (q : Range) :=
  ∃ w ∈ writes c, w.1.toNat≤q.1.toNat ∧ q.1.toNat+q.2≤w.1.toNat+w.2 ∧ w.1.toNat+w.2≤Memory.userLimit

private theorem stackWord {c : ExitCall} (low : StackLow c) (off : Nat) (last : off≤64) (first : 8≤off) :
    InWrites c (c.rsp-BitVec.ofNat 64 off,8) := by
  refine ⟨(c.rsp-64,64),List.mem_cons_self,?_⟩
  have base := address low (off:=64) (by decide)
  change (c.rsp-64).toNat=c.rsp.toNat-64 at base
  simp only [base,address low last]
  obtain ⟨lower,upper⟩ := low
  omega

private theorem flagRoom (c : ExitCall) : InWrites c (Crt.Dtor.completed,1) :=
  ⟨_,by simp [writes],Nat.le_refl _,Nat.le_refl _,by decide⟩

private theorem lockRoom (c : ExitCall) : InWrites c (lockAddr,4) :=
  ⟨_,by simp [writes],Nat.le_refl _,Nat.le_refl _,by decide +kernel⟩

theorem viewAtLock (c : ExitCall) (low : StackLow c) (w : Regs) (sp : w[4]=⟨64,c.rsp-8⟩) :
    View c w (ExitProof.locked c (ExitSyms.of place_exit)) := by
  refine ⟨by change w[4].get 64=_; rw [sp]; rfl,?_⟩
  have fr : KeptBytes c.mem (ExitProof.locked c (ExitSyms.of place_exit)) [(c.rsp-8,8),(lockAddr,4)] :=
    (KeptBytes.store ..).trans (KeptBytes.store ..)
  apply (KeptBytes.refl c.mem (writes c)).absorb fr
  intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact stackWord low 8 (by decide) (by decide)
  · exact lockRoom c

theorem View.pushFrame {c w m} (v : View c w m) (low : StackLow c) (i : Nat) :
    KeptBytes c.mem (push w m i) (writes c) := by
  have eq : word w 4-8=c.rsp-16 := by rw [v.sp]; bv_omega
  apply v.frame.absorb (show KeptBytes m (push w m i) [(word w 4-8,8)] from KeptBytes.store ..)
  intro q member; obtain rfl := List.mem_singleton.mp member; rw [eq]
  exact stackWord low 16 (by decide) (by decide)

theorem View.afterFini {c w m} (v : View c w m) (low : StackLow c) (a : Call)
    (atSlot : a.rsp=c.rsp-16) (store : a.mem=push w m 17) {z n}
    (sp : z[4]=⟨64,word w 4⟩) (kept : KeptBytes a.mem n (Crt.FiniArray.writes a)) : View c z n := by
  refine ⟨by change z[4].get 64=_; rw [sp,Value.get_mk64,v.sp],?_⟩
  have frame := v.pushFrame low 17
  rw [←store] at frame
  apply frame.absorb kept
  have childWord (i : Fin 7) : InWrites c (Crt.FiniArray.slot a i,8) := by
    have addr : Crt.FiniArray.slot a i=c.rsp-BitVec.ofNat 64 (16+8*i.val) := by
      unfold Crt.FiniArray.slot StackWords.slot
      rw [atSlot,BitVec.ofNat_add]; bv_omega
    rw [addr]; exact stackWord low _ (by omega) (by omega)
  intro q h
  simp only [Crt.FiniArray.writes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact childWord _ | exact flagRoom c

end ProvableZdr.Llama2c.Exit.History
