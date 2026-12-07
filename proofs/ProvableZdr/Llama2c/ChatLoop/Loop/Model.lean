import ProvableZdr.Llama2c.ChatLoop.Loop.Output
import ProvableZdr.Llama2c.ChatLoop.Loop.Storage

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Output

/-- Largest forward-and-scan allowance among the admitted positions. -/
def modelBudget : Nat := 9 + (65638 + 32 * Compute.Forward.Run.perLayer 85 511 + 262872465) + 256004

theorem modelPrice {s v m arrays writes} (admits : ForwardSite.Input s v m arrays writes) :
    ForwardSite.budget s v m arrays writes ≤ modelBudget := by
  have fit : (ForwardSite.position s v).toNat < 512 := admits.forward.position
  change 9+(65638+32*Compute.Forward.Run.perLayer 85 (ForwardSite.position s v).toNat+262872465)+256004 ≤ _
  unfold modelBudget Compute.Forward.Run.perLayer Compute.Forward.Heads.Layer.costPerHead
  omega

/-- Execute the entire model body and the selected output path. The bound is
    uniform even when the activation, the token and the formatter input change
    on each position. -/
theorem modelToLimit {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s v m arrays writes H phase prior pos fresh} (c : Context) (st : List (Frame KernelData))
    (admits : ForwardSite.Input s v m arrays writes) (atPos : (ForwardSite.position s v).toNat = pos)
    (mem : MemoryAt c m H phase) (apart : Musl.Stdio.StackApart m c.files ([(word v 4-8,8)]++writes))
    (stack : word v 4 = Alloc.sp c.caller) (sampler : word v 13 = word c.caller.args 2)
    (ctrl : savedControls v = savedControls c.caller.args) (df : v[22].get 1 = 0)
    (count : Assistant.length v = memLoad m (Alloc.sp c.caller + 92) 32)
    (idx : (Assistant.index v).toNat ≤ (Assistant.length v).toNat)
    (forced : fresh = true → (Assistant.index v).toNat < (Assistant.length v).toNat)
    (spent : Musl.Stdio.outputUsed c.session prior ≤ prefixLimit pos)
    (guide : Musl.Stdio.outputUsed c.session m ≤ Musl.Stdio.outputUsed c.session prior + guideBytes pos fresh)
    (writesSafe : WriteLayout c H ([(word v 4-8,8)]++writes))
    (persistent : KernelData → Prop)
    (retain : ∀ store, KeptBytes m store ([(word v 4-8,8)]++writes) → persistent store)
    (history : HistoryRule) {B : Musl.Fmt.ScanCall → Nat} (scanner : ∀ a, Decode.Scan.Checked a → Decode.Scan.Runs a (B a))
    (scanBudget printBudget flushBudget b : Nat)
    (layout : ∀ out store, ForwardSite.Sampled s v out m → KeptBytes m store ([(word v 4-8,8)]++writes) →
      InputWindow c.session H c.files phase store →
      OutputLayout (K:=K) c.tid obs Q acc s out store (word c.caller.args 6) (memLoad store (word c.caller.args 6) 64) c.session H c.files phase B
        scanBudget printBudget flushBudget (fun k => storedCount c H (Assistant.length v) k ∧ persistent k) history)
    (next : ∀ out w store rs, ForwardSite.Sampled s v out m → AtLimit s out w → State c (pos+1) w store →
      persistent store → history.holds rs → CallsSegment L c.tid obs Q b (acc++callsObserved obs rs) (atAction s .next w store st)) :
    CallsSegment L c.tid obs Q (modelBudget+max 167 (scanBudget+printBudget+flushBudget+67)+b) acc
      ((ForwardSite.block s v m).withStack st) := by
  obtain ⟨out, store, ⟨j, hj, path⟩, sample, frame, win⟩ := sampleWindow admits mem.input apart
  have size : (Assistant.length v).toNat < 2^31 := count ▸ mem.tokensValid.length
  have ix : Assistant.index out = Assistant.index v := congrArg (BitVec.setWidth 32) sample.rbx
  have len : Assistant.length out = Assistant.length v := congrArg (BitVec.setWidth 32) sample.r12
  have fit : (ForwardSite.position s v).toNat < 512 := admits.forward.position
  have before := costOfRoom mem.input.1.budget (fun _ => apart.outputRoom frame mem.input.1)
  obtain ⟨_, eq⟩ := frame.eq
  have current : CallsTaskEntry store c.tid := mem.task.of_tasks (by rw [eq]) (by rw [eq])
  have run := outputPosition (K:=K) (L:=L) (Q:=Q) (obs:=obs) (acc:=acc) (s:=s) st sample.token
    (ix ▸ Nat.lt_of_le_of_lt idx size) (len ▸ size) (atPos ▸ fit) spent (Nat.le_trans before guide)
    (fun yes => ix ▸ len ▸ forced yes) win current
    (fun k => storedCount c H (Assistant.length v) k ∧ persistent k) history
    ⟨by rw [count]; exact mem.toStorage.afterWrites frame writesSafe, retain store frame⟩ scanner
    scanBudget printBudget flushBudget b (layout out store sample frame win)
    (fun w n rs lim live logged input charge task => by
      have result := progress sample lim fit
      have state : State c (pos+1) w n :=
        ⟨⟨H, phase, live.1.1, input, mem.phaseAfterPrompt, task⟩, lim.stack.trans (sample.stack.trans stack),
         lim.sampler.trans (sample.sampler.trans sampler), lim.controls.trans (sample.controls.trans ctrl),
         (lim.df.trans sample.df) ▸ df, lim.count.trans (len.trans live.1.2.symm),
         lim.bx ▸ lim.count ▸ ix ▸ len ▸ idx, result.2.2, charge⟩
      exact next out w n rs sample lim state live.2 logged)
  have price := modelPrice admits
  apply (CallsInvariant.steps (fun loc => ?_) (path.append st) run).mono (by omega)
  exact loc "chat" _ (ForwardSite.label s) _ ForwardSite.lookup (by cases s <;> rfl)

end ProvableZdr.Llama2c.ChatLoop.Loop
