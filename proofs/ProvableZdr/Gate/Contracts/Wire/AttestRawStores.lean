import ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory
import ProvableZdr.Gate.Contracts.Wire.AttestEncoderSpan
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part09

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs CryptoBridge X86 X86Proofs X86.UserProcess X86Proofs.Lift

private noncomputable def rawRow (i : Fin 4) : GateEffectSite :=
  match i with
  | 0 => storeEffects09[19]'(by decide +kernel)
  | 1 => storeEffects09[20]'(by decide +kernel)
  | 2 => storeEffects09[21]'(by decide +kernel)
  | 3 => storeEffects09[22]'(by decide +kernel)

private def rawPC : Nat → BitVec 64
  | 0 => 0x402ec8 | 1 => 0x402ed0 | 2 => 0x402ed8 | 3 => 0x402ee0 | _ => 0x402eec

private def rawStores (i : Fin 4) (sp request len buf : BitVec 64) : List (Nat × UInt8) :=
  match i with
  | 0 => writeBytes ⟨(Operand.mem (sp+0x80) : Operand 64),request⟩
  | 1 => writeBytes ⟨(Operand.mem (sp+0x88) : Operand 64),len⟩
  | 2 => writeBytes ⟨(Operand.mem (sp+0x90) : Operand 64),buf⟩
  | 3 => writeBytes ⟨(Operand.mem (sp+0x98) : Operand 64),0x3000⟩

private theorem row_facts : ∀ i : Fin 4, (rawRow i).pc = rawPC i.val ∧
    ∀ s, let eff := (rawRow i).effect s
      eff.rip = rawPC (i.val+1) ∧
      eff.writes.flatMap writeBytes = rawStores i (s.regValue .rsp) (s.regValue .rcx)
        (s.regValue .rax) (s.regValue .rbx) ∧
      Component.reg 1 ∉ eff.components ∧ Component.reg 0 ∉ eff.components ∧ Component.reg 3 ∉ eff.components := by
  repeat' (refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩; · exact ⟨rfl,fun _ => ⟨rfl,rfl,of_decide_eq_true rfl,of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩)
  exact fun j => Fin.elim0 j

private theorem raw_written : ∀ i : Fin 4, ∀ j : Fin 32, j.val < (i.val+1)*8 →
    let last := attestLastByte (0x447a50+j.val) (rawStores i 0x4479d0 0x447bb0 143 0x44e040)
    last = some (attestRawHeader[j.val]!) ∨ last = none ∧ j.val < i.val*8 := by decide +kernel

private def RawAt (i : Nat) (s : KernelState) : Prop :=
  s.RIP = rawPC i ∧ s.regValue .rcx = 0x447bb0 ∧ s.regValue .rax = 143 ∧
    s.regValue .rbx = 0x44e040 ∧
    ∀ j : Fin 32, j.val < i*8 → Control.gateByte s (0x447a50+j.val) = some (attestRawHeader[j.val]!)

private theorem raw_step {h s u i es} (n : Fin 4) (m : Control.MachineControl h s)
    (active : Control.selected s) (src : RawAt n.val s) (run : Engine.step P s (.run i) = .next u es) :
    RawAt (n.val+1) u ∧ KernelTables s u := by
  obtain ⟨atPC,request,len,buf,old⟩ := src
  obtain ⟨loc,effect⟩ := row_facts n
  obtain ⟨next,bytes,rcx,rax,rbx⟩ := effect (attemptState s i.bits)
  have pos := atPC.trans loc.symm
  obtain ⟨holds,mem⟩ := (rawRow n).step m active pos run
  have sp : s.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    apply m.dispatcher.stack _ (Control.activeContext active.1 active.2)
    left
    change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4
    rw [atPC]
    exact (by decide +kernel : ∀ j : Fin 4, 0x4011b1 ≤ (rawPC j.val).toNat ∧ (rawPC j.val).toNat ≤ 0x4057e4) n
  have writes : pid1Stores s i = rawStores n 0x4479d0 0x447bb0 143 0x44e040 := by
    unfold pid1Stores
    rw [pos,(rawRow n).placed]
    simp only [(rawRow n).emits,bytes]
    change rawStores n (s.regValue .rsp) (s.regValue .rcx) (s.regValue .rax) (s.regValue .rbx) = _
    rw [sp,request,len,buf]
  refine ⟨⟨holds.rip.trans next,(show u.regValue .rcx = s.regValue .rcx from holds.agrees.agree (.reg 1) rcx rfl).trans request,
    (show u.regValue .rax = s.regValue .rax from holds.agrees.agree (.reg 0) rax rfl).trans len,(show u.regValue .rbx = s.regValue .rbx from holds.agrees.agree (.reg 3) rbx rfl).trans buf,?_⟩,
    by unfold KernelTables; rw [mem]⟩
  intro j needed
  have byte := attest_store_lookup m active mem (a := 0x447a50+j.val) (by omega) (by have := j.isLt; omega)
  rw [writes] at byte
  rcases raw_written n j needed with new | ⟨miss,prior⟩
  · rw [new] at byte; exact byte
  · rw [miss] at byte; exact byte.trans (old j prior)

private theorem raw_path {s steps t} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (machines : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x402eec)
    (n : Nat) (bound : n ≤ 4) (atStart : RawAt n s) (finish : t.RIP = 0x402eec) : RawAt 4 t := by
  induction path generalizing n with
  | nil =>
    have last : ∀ j : Fin 5, rawPC j.val = 0x402eec → j.val = 4 := by decide +kernel
    have eq := last ⟨n,by omega⟩ (atStart.1.symm.trans finish)
    exact eq ▸ atStart
  | @cons k d u es tail t step _ _ ih =>
    have ms := fun e (h : e ∈ tail) => machines e (List.mem_cons_of_mem _ h)
    have ft := fun e (h : e ∈ tail) => first e (List.mem_cons_of_mem _ h)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := ran
      obtain ⟨task,found,user⟩ := solo.user
      have live : Control.selected k := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
      have less : n < 4 := by
        have ne : n ≠ 4 := fun eq => first _ List.mem_cons_self i rfl (by simpa only [eq,rawPC] using atStart.1)
        omega
      obtain ⟨_,m⟩ := machines _ List.mem_cons_self
      obtain ⟨next,frame⟩ := raw_step ⟨n,less⟩ m live atStart step
      exact ih (solo.of_tables frame) ms ft _ (by omega) next finish
    · obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (ran ⟨i,eq⟩).elim) step
      · apply ih (view.solo solo) ms ft n bound _ finish
        exact ⟨((congrArg (·.RIP) view.cpu).trans rfl).trans atStart.1,
          ((congrArg (fun x : KernelState => x.regValue .rcx) view.cpu).trans rfl).trans atStart.2.1,
          ((congrArg (fun x : KernelState => x.regValue .rax) view.cpu).trans rfl).trans atStart.2.2.1,
          ((congrArg (fun x : KernelState => x.regValue .rbx) view.cpu).trans rfl).trans atStart.2.2.2.1,
          fun j needed => (show Control.gateByte u _ = Control.gateByte k _ by
            simp only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]).trans (atStart.2.2.2.2 j needed)⟩
      · contradiction

/-- The four stores of block 90 produce the complete raw ioctl header in
release memory. The indexed suffix carries these bytes to the pending reply. -/
theorem ioctl_raw_header_of_stores {h s h' t last r}
    (span : AttestGateSpan 0x402ec8 [0x402eec] h s h' t) (finish : t.RIP = 0x402eec)
    (request : s.regValue .rcx = 0x447bb0) (length : s.regValue .rax = 143)
    (buffer : s.regValue .rbx = 0x44e040)
    (untilReply : AttestUnwritten 0x447a50 32 h' t last r) :
    ∀ j : Fin 32, Control.gateByte r (0x447a50+j.val) = some (attestRawHeader[j.val]!) := by
  obtain ⟨_,_,ep,active,pc,path,ms,first⟩ := span.path
  simp only [List.mem_singleton] at first
  have h' := raw_path path (dispatcher_solo ep active (by rw [pc]; decide)) ms first 0 (by decide)
    ⟨pc,request,length,buffer,fun _ lt => by cases lt⟩ finish
  exact fun j => (untilReply.byte j).trans (h'.2.2.2.2 j j.isLt)

end ProvableZdr.Gate.Contracts.Wire
