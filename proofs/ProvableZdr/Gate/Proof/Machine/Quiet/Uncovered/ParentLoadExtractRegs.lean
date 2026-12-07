import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadBlock
import ProvableZdr.Gate.Contracts.CallSetup.ExtractDescriptorWords

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser CallSetup X86 CryptoBridge

/-- The four HKDF extract sites set all six argument registers on their actual histories. -/
theorem extract_caller (k : ExtractSite) {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (sel : Control.selected s) (ip : s.RIP.toNat = k.pc)
    (mem : ExtractMemory k s) : ExtractCaller k s := by
  let rows := extractRows k
  let b := k.span
  let start := b.steps - rows.length
  have block : b ∈ callBlocks := List.getElem_mem ..
  have endPC : (b.pc b.steps).toNat = k.pc := by cases k <;> decide +kernel
  have regs := caller_registers block rows start (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel) past inv sel
    (BitVec.toNat_inj.mp (ip.trans endPC.symm))
  have word (g : Syntax.Reg) (n : Nat) (computed : rows.foldl AssignmentRule.assign phaseRegs g = some (BitVec.ofNat 64 n))
      (small : n < 2^64) : reg s g = n := by
    have eq := congrArg BitVec.toNat (regs g _ computed)
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at eq
    cases g <;> exact eq
  exact ⟨word .rdi _ (by cases k <;> decide +kernel) (by decide),
    word .rsi _ (by cases k <;> decide +kernel) (by decide),
    word .rdx _ (by cases k <;> decide +kernel) (by cases k <;> decide),
    word .rcx _ (by cases k <;> decide +kernel) (by cases k <;> decide),
    word .r8 _ (by cases k <;> decide +kernel) (by cases k <;> decide),
    word .r9 _ (by cases k <;> decide +kernel) (by decide),mem.1,mem.2⟩

/-- The first extract uses RAX for the fourth input pointer. Its immediately preceding
LEA computes RSP + 0x48; the intervening idle states preserve RAX. -/
theorem extract_lea {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (sel : Control.selected s) (pc : s.RIP = 0x403497) : s.regValue .rax = 0x447a18 := by
  let b := ExtractSite.eae.span
  let j := b.steps - 13
  let path : InstructionPath := ⟨b.pc,j+1⟩
  let F (_ : Nat) (s : KernelState) := s.regValue .rax = 0x447a18
  have block : b ∈ callBlocks := List.getElem_mem ..
  have incoming {hist st v} (prior : PriorTransfers hist) (iv : Invariant installed hist st v) :
      ¬ ExceptionalIncoming hist path := by
    rintro ⟨p,e,t,w,cut,src,k,after,bad⟩
    apply prior.noExceptional iv (crypto_caller_protected block) (crypto_caller_single block)
    exact ⟨p,e,t,w,cut,src,⟨k.val,Nat.lt_of_lt_of_le k.isLt (by decide +kernel : j+1 ≤ b.steps)⟩,after,bad⟩
  have only (k : Fin path.steps) (lo : j ≤ k.val) : k.val = j := by
    have hi : k.val < j+1 := k.isLt
    omega
  have result := field_of_path_steps_when (b := path) PriorTransfers
    (fun {a e} hist {p x t} cut => hist (pre := p) (e := x) (post := t ++ [e]) (by simp [cut]))
    incoming j F (fun k lo => by change ¬ ChildWindow (b.pc k.val).toNat ∧ b.pc (k.val+1) ≠ 0x400000
                                 rw [only k lo]; decide +kernel)
    (fun view old => (Receive.register_view view .rax).trans old) (by
      intro k lo a t v i u es _ iv on ip _ step
      change t.RIP = b.pc k.val at ip
      rw [only k lo] at ip
      let row := privconst% ProvableZdr.Gate.Contracts.CallSetup.ExtractDescriptorWords ProvableZdr.Gate.Proof.CallSetup.eaeAddress
      obtain ⟨ext,set⟩ := row.run iv.endpoint.refined.machine on (ip ▸ (by decide +kernel)) step
      have sp : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
        (iv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext on.1 on.2)
          (.inl (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [ip]; decide +kernel)))
      refine ⟨by unfold KernelTables; rw [ext],?_⟩
      change u.regValue .rax = _
      have value := set .rax
      change u.regValue .rax = t.regValue .rsp + 0x48 at value
      simpa [sp] using value)
    past inv (k := j+1) (by omega) (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,pc.trans (by decide +kernel)⟩
  exact result.2

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
