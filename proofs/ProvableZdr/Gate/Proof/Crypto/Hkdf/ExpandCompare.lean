import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.ReadRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.InvocationRows
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- CMP checks the slice count once and compares the advanced descriptor pointer against the
end of the table at both loop exits. The epilogue compares the saved output length with 8161. -/
inductive DescriptorCompare where | count | shortCursor | compressedCursor | resultLength

namespace DescriptorCompare

def pc : DescriptorCompare → BitVec 64
  | .count => 0x2000f6cb | .shortCursor => 0x2000f713 | .compressedCursor => 0x2000f7e2 | .resultLength => 0x2000f290

def displacement : DescriptorCompare → Nat | .count => 248 | .resultLength => 224 | _ => 440

def length : DescriptorCompare → Nat | .count => 9 | .resultLength => 12 | _ => 8

def operand (site : DescriptorCompare) : ScalarLoad :=
  ⟨site.pc,site.length,.sib 4 none 0 (.d32 (BitVec.ofNat 32 site.displacement)),64,13⟩

private def compare (site : DescriptorCompare) (reg word : BitVec 64) : StatusFlags :=
  match site with | .count => cmpSpec word 0 | .resultLength => cmpSpec word 8161 | _ => cmpSpec reg word

def effect {σ} [PhysicalMemory σ] (site : DescriptorCompare) (s : X86.State σ) : X86Proofs.Effect :=
  { rip := site.pc + BitVec.ofNat 64 site.length, flags := some (.ofStatusFlags
      (site.compare s.GPR[gprIndex 13] (memLoad s.external (site.operand.addr s) 64))) }

theorem registered (site : DescriptorCompare) : StackRow.Matched HkdfBody.table site.pc
    (DataLoadPre site.pc site.operand.addr 8) (ForAllInputs (DataLoadPre site.pc site.operand.addr 8))
    site.effect site.effect := by
  cases site <;> exact StackRow.register rfl rfl rfl

theorem atDepth {e : Edge} {h ret state initial args tick live f g n m} (site : DescriptorCompare)
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (start : StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick live site.pc 920) :
    StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) GuardOp.live (site.pc+BitVec.ofNat 64 site.length) 920 := by
  have atPC : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick site.pc live := ⟨start.paired,fun h => (start.position h).1⟩
  apply RegisterEffect.AtPC.withStack src start _ (by cases site <;> exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply atPC.advance src
  intro r p k here i
  have rd := start.paired.2 here
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨row,found,rules,rg,kg,raw,kern,safe,len⟩ := site.registered.row
  have ip : k.RIP = site.pc := cur.fullCPU.rip.symm.trans (start.position here).1
  let offset := 920-site.displacement
  have addr : site.operand.addr r = stackPtr initial-BitVec.ofNat 64 offset := by
    have sp := (start.position here).2
    dsimp only [offset]
    cases site
    · change stackPtr r + 248 = stackPtr initial - 672
      rw [sp]; bv_omega
    case resultLength =>
      change stackPtr r + 224 = stackPtr initial - 696
      rw [sp]; bv_omega
    all_goals change stackPtr r + 440 = stackPtr initial - 480
    all_goals rw [sp]; bv_omega
  have fit : offset ≤ Wrapper.expand.stackBudget := by cases site <;> decide
  have top : 8 ≤ offset+8 := by omega
  have mem := P256.Proofs.Program.stack_sub_readable wrapper.stack fit top
  have read : MemReadable r (site.operand.addr r) 8 :=
    addr ▸ P256.Proofs.Program.readable_of_grow mem (fun a => (here.backed a).1)
  have resident := keyResidentAtEntry .expand v facts.reached facts.endpoint facts.call facts.footprint
  have watch (j : Nat) (hj : j < 8) : v.watch (site.operand.addr r + BitVec.ofNat 64 j) := by
    apply ScalarStore.watchFootprint facts.footprint src resident
    · have bound := read.low
      have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add_of_lt (by rw [small]; omega),small]
      omega
    · apply stackBytesInsideEntry (im := .hkdf) .expand v wrapper.stack fit (by cases site <;> decide : 8 ≤ offset)
      exact addr ▸ (show (Component.mem (site.operand.addr r) 8).Covers _ from ⟨j,hj,rfl⟩)
  have width : site.operand.bits/8 = 8 := by cases site <;> decide
  obtain ⟨rp,sp,kp,shadow⟩ := Compression.operandGuards (w := .expand) (by decide) v facts.footprint
    src here site.operand ip (by rw [width]; exact read) (by rw [width]; exact watch) i
  rw [width] at rp sp kp shadow
  have project {a} (cpu : Ascon.AtCPU v.watch a k)
      (watched : ∀ j < 8, v.watch (site.operand.addr a + BitVec.ofNat 64 j)) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [raw,kern]
    have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
    have ea : site.operand.addr (attemptState k i.bits) = site.operand.addr a := site.operand.addr_eq cpu.regs.symm
    have same : site.effect a = site.effect (attemptState k i.bits) := by
      simp only [effect,ea,regs,cpu.bytes.load (site.operand.addr a) 64 watched]
    rw [← same]
    refine ⟨rfl,rfl,?_⟩
    intro f _
    cases f <;> exact ⟨_,rfl,rfl⟩
  have empty : (row.ramEffect r).writes = [] := raw ▸ rfl
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src (ip ▸ found) rules safe len rd.ram rd.shadow rd.kernel
    i (rg ▸ rp) (rg ▸ sp) (kg ▸ kp) (project cur.fullCPU watch) (project cur.smallCPU shadow)
    (fun _ h => (List.not_mem_nil (empty ▸ h)).elim) (fun _ h => (List.not_mem_nil (empty ▸ h)).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩,
    big.ramHeld.rip.trans (by rw [raw]; rfl)⟩

end DescriptorCompare
end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
