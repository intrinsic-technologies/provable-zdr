import ProvableZdr.Gate.Contracts.CallSetup.GcmEntryFrame

namespace ProvableZdr.Gate.Proof.CallSetup
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Spec Spec.Gate LinuxUser Crypto AesGcm.Spec.Program

/-- Caller-side values at the READY and REP seal instructions. -/
structure GcmSealCallers : Prop where
  ready : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401319 →
    reg s .rdi = 0x451070 ∧ reg s .rsi = 0x407142 ∧ reg s .rdx = 0x407131 ∧
    reg s .rcx = 17 ∧ reg s .r8 = 0x5510e9 ∧ s.RFLAGS.DF = 0
  reply : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40659f →
    reg s .rdi = 0x451070 ∧ reg s .rdx = 0x4072d8 ∧ reg s .rcx = 15 ∧
    reg s .r8 = 0x5510f1 ∧ s.RFLAGS.DF = 0

theorem callSetup_gcmSeal_at {h}
    (readyAt : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401319 →
      reg s .rdi = 0x451070 ∧ reg s .rsi = 0x407142 ∧ reg s .rdx = 0x407131 ∧
      reg s .rcx = 17 ∧ reg s .r8 = 0x5510e9 ∧ s.RFLAGS.DF = 0)
    (replyAt : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40659f →
      reg s .rdi = 0x451070 ∧ reg s .rdx = 0x4072d8 ∧ reg s .rcx = 15 ∧
      reg s .r8 = 0x5510f1 ∧ s.RFLAGS.DF = 0) : SetupAt sealOp h := by
  intro e ret w _ inv src call ip
  have m := inv.endpoint.refined.machine
  have selected := active call
  have cut := Control.activeContext selected.1 selected.2
  have rows : ∃ site : GcmSite, e.before.RIP.toNat = site.pc ∧ GcmRegisters site e.before := by
    have pcs : e.before.RIP.toNat = 0x401319 ∨ e.before.RIP.toNat = 0x40659f := by simpa [sealOp] using src
    rcases pcs with ready | reply
    · have pc : e.before.RIP = 0x401319 := BitVec.toNat_inj.mp ready
      obtain ⟨key,iv,ad,size,out,df⟩ := readyAt inv selected pc
      have n : reg e.before .r9 = 5 := congrArg BitVec.toNat (m.dispatcher.readySeal _ cut pc).2
      exact ⟨.ready,ready,key,iv,ad,size,out,Nat.le_of_eq n,df⟩
    · have pc : e.before.RIP = 0x40659f := BitVec.toNat_inj.mp reply
      obtain ⟨key,ad,size,out,df⟩ := replyAt inv selected pc
      obtain ⟨_,_,_,len,iv⟩ := m.dispatcher.replySeal _ cut pc
      have n : reg e.before .r9 = 13857 := congrArg BitVec.toNat len
      exact ⟨.reply,reply,key,iv,ad,size,out,Nat.le_of_eq n,df⟩
  obtain ⟨site,pc,caller⟩ := rows
  have regs := caller.pushed m call
  have encrypt : site.tagBytes = 16 ∧ site.returnBytes = 16 ∧ 0x5510e1 ≤ site.placement.buf := by
    rw [pc] at src
    cases site <;> simp [GcmSite.pc, sealOp] at src <;> exact ⟨rfl,rfl,by decide⟩
  have stack := seal_stack_bounds m call
  have cap := (seal_capacity m call src).1
  obtain ⟨a,obs⟩ := gcm_observed m call regs
  have length : reg e.after .r9 = a.data.size := obs.2.2.2.2.2.2.2
  refine ⟨⟨stack.1,stack.2,?_⟩,⟨a,obs,length ▸ cap⟩,?_⟩
  · change 0x5510e1 ≤ reg e.after .r8
    rw [regs.output]; exact encrypt.2.2
  · intro b seen
    have rip : e.after.RIP.toNat = 0x30001380 := ip
    have tag : (if e.after.RIP.toNat = 0x30001380 then 16 else 0) = site.tagBytes := by
      rw [rip,encrypt.1]; decide
    obtain ⟨r,v,ready,foot,layout,word⟩ := gcm_entry_frame site m call pc regs aes128gcmEncryptInPlace
      rfl tag b seen.1
    rw [encrypt.1,encrypt.2.1] at layout
    exact ⟨r,v,ready,gcmSealEntryAt v rip seen.1 layout (word _ seen.2),foot⟩

theorem callSetup_gcmSeal_of_callers (callers : GcmSealCallers) : Setup sealOp :=
  fun {_} => callSetup_gcmSeal_at (fun inv => callers.ready inv) (fun inv => callers.reply inv)

end ProvableZdr.Gate.Proof.CallSetup
