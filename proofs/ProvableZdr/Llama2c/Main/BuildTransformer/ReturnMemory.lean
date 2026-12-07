import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry
import ProvableZdr.Llama2c.Main.BuildTransformer.Frame
import ProvableZdr.Llama2c.Main.BuildTransformer.Store

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c Concrete Mallocng

/-- Between the mapper and the allocator the only changes to kernel data
    come from accepted armed-timer expiries. -/
inductive ReturnStores (start : KernelData) : KernelData → Prop where
  | start : ReturnStores start start
  | expire {m file f st dl} (before : ReturnStores start m)
      (found : m.openFiles.openFiles.get? file = some f)
      (target : f.target = .timerfd st) (armed : st.timer = .armed dl) (tm : TimeState) :
      ReturnStores start (expiredKernel m file st dl tm)

/-- The mapper's ten allocation fields and mapping record depend on the kernel store. -/
theorem weightsOfStore {l H base} {s t : KernelState} (store : t.external = s.external)
    (weights : WeightPrefix l H s base) : WeightPrefix l H t base := by
  obtain ⟨owns, distinct, classifier, fd, length, mapping⟩ := weights
  constructor <;> rw [store] <;> assumption

namespace ReturnStores

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

theorem words {s t : KernelState} (run : ReturnStores s.external t.external)
    {addr size value} (was : Word s addr size value) : Word t addr size value := by
  have same {m} (steps : ReturnStores s.external m) :
      m.currentSpace? = s.external.currentSpace? ∧ m.backing = s.external.backing := by
    induction steps with
    | start => exact ⟨rfl, rfl⟩
    | expire _ _ _ _ _ ih => exact ih
  obtain ⟨space, backing⟩ := same run
  simpa only [Word, space, backing] using was

theorem readable {k m addr n} (run : ReturnStores k m) (h : Readable k addr n) : Readable m addr n := by
  induction run with
  | start => exact h
  | expire _ _ _ _ _ ih => exact ih

theorem load {k m} (run : ReturnStores k m) (addr : BitVec 64) (n : Nat) :
    memLoad m addr n = memLoad k addr n := by
  induction run with
  | start => rfl
  | expire _ _ _ _ _ ih => exact ih

/-- The original cut resources evaluated against the current kernel data.
    The cut's original registers stay available throughout the induction. -/
structure Resources (l : Launch) (s : KernelState) (H : HeapState) : Prop where
  safe : Safe l.initial s l.tid l.ports
  kernel : KernelFacts l s
  files : StdioInv l s H
  heap : HeapInv (heapEnv l) s.external H
  shutdown : ExitReads s.external
  tid : memLoad s.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val
  aux : H.ctx.initDone = 0 → Readable s.external 0x417368 8 ∧
    Auxv s H (memLoad s.external 0x417368 64)

theorem Resources.atCut {l a ds H} (cut : CutState l a ds H)
    (at_ : At l a (atPrefix l ds)) (main : a ≠ .elf) : Resources l (atPrefix l ds) H :=
  ⟨at_.2.2, cut.kernel, cut.files, cut.heap.inv, cut.shutdown, cut.tid main, cut.auxv main⟩

theorem resources {l H} {s t : KernelState} (run : ReturnStores s.external t.external)
    (start : Resources l s H) : Resources l t H := by
  have transport {m} (steps : ReturnStores s.external m) : Resources l {s with external := m} H := by
    induction steps with
    | start => exact start
    | expire _ found target armed tm ih =>
      exact ⟨ProvableZdr.Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry _ tm ih.safe found target,
        kernelAfterExpiry _ tm ih.kernel ih.safe found target armed, stdioAfterExpiry _ tm ih.files found target,
        heapAfterExpiry ih.heap _ _ _ tm, ⟨ih.shutdown.fini, ih.shutdown.weak, ih.shutdown.lock, ih.shutdown.tid, ih.shutdown.flag⟩, ih.tid, ih.aux⟩
  have h := transport run
  exact ⟨safeOfStore (s := {s with external := t.external}) rfl h.safe,
    kernelFactsOfStore (s := {s with external := t.external}) rfl h.kernel,
    stdioOfStore (s := {s with external := t.external}) rfl h.files,
    h.heap, h.shutdown, h.tid, h.aux⟩

theorem locals {l H base} {s t : KernelState} (run : ReturnStores s.external t.external)
    (h : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocalsMem l H s base)
    (fs : Llama2c.word (argsOf (Machine.ThreadContext.capture t)) 53 = Llama2c.word (argsOf (Machine.ThreadContext.capture s)) 53)
    (df : (argsOf (Machine.ThreadContext.capture t))[22].get 1 = (argsOf (Machine.ThreadContext.capture s))[22].get 1) :
    ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocalsMem l H t base := by
  have transport {m} (steps : ReturnStores s.external m) :
      ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocalsMem l H {s with external := m} base := by
    induction steps with
    | start => exact h
    | expire _ _ _ _ _ ih => exact localsAfterExpiry ih _ _ _ _
  exact mainLocalsMemOfStore (s := {s with external := t.external}) (t := t) rfl fs df (transport run)

theorem files {l H base} {s t : KernelState} (run : ReturnStores s.external t.external)
    (h : CheckpointFiles l H s base) : CheckpointFiles l H t base := by
  have transport {m} (steps : ReturnStores s.external m) : CheckpointFiles l H {s with external := m} base := by
    induction steps with
    | start => exact h
    | expire _ found target _ tm ih => exact checkpointFilesAfterExpiry _ tm ih found target
  exact checkpointFilesOfStore (s := {s with external := t.external}) (t := t) rfl (transport run)

/-- Accepted timer expiries preserve the mapper's pointers, allocation identities,
and the readable file mapping at the same main-frame address. -/
theorem weights {l H base} {s t : KernelState} (run : ReturnStores s.external t.external)
    (before : WeightPrefix l H s base) : WeightPrefix l H t base := by
  have held {m} (steps : ReturnStores s.external m) : WeightPrefix l H {s with external := m} base := by
    induction steps with
    | start => exact before
    | expire _ _ _ _ _ ih =>
      obtain ⟨owns, distinct, classifier, fd, length, mapping⟩ := ih
      exact ⟨owns, distinct, classifier, fd, length, mapping⟩
  exact weightsOfStore (s := {s with external := t.external}) rfl (held run)

theorem weightsCompute {H base} {m n : KernelData} (run : ReturnStores m n)
    (before : WeightsCompute H m base) : WeightsCompute H n base := by
  induction run with
  | start => exact before
  | expire _ _ _ _ _ ih => exact ih.of_space_backing rfl rfl

theorem config {addr} {s t : KernelState} (run : ReturnStores s.external t.external)
    (h : CheckpointConfigAt s addr) : CheckpointConfigAt t addr := by
  have transport {m} (steps : ReturnStores s.external m) : CheckpointConfigAt {s with external := m} addr := by
    induction steps with
    | start => exact h
    | expire _ _ _ _ _ ih => exact ih
  exact checkpointConfigOfStore (s := {s with external := t.external}) (t := t) rfl (transport run)

/-- Reassemble both the reached cut and its exact decision-prefix witness. -/
theorem boundary {l a b ds turns H} (source : CutState l a ds H) (main : a ≠ .elf)
    (start : At l a (atPrefix l ds)) (span : OutsidePrefix l ds turns)
    (stores : ReturnStores (atPrefix l ds).external (atPrefix l (ds ++ turns)).external)
    (current : (atPrefix l (ds ++ turns)).external.current = some l.tid)
    (user : ∃ t, (atPrefix l (ds ++ turns)).external.task? l.tid = some t ∧ t.phase = .user)
    (pc : (atPrefix l (ds ++ turns)).RIP = b.pc) (layout : b.layout l (atPrefix l (ds ++ turns)))
    (budget : BudgetAt l b H) (reentry : Reentry (atPrefix l (ds ++ turns)))
    (saved : Saved l b (ds ++ turns)) (extra : CutExtra b l (ds ++ turns) H (atPrefix l (ds ++ turns))) :
    SiteBoundary l b (ds ++ turns) := by
  have now := stores.resources (Resources.atCut source start main)
  obtain ⟨fixed, k, receipts⟩ := source.heap.history
  have paid := receipts.travel turns (OrdinaryTravel.noReturn span.noEntry source.closed.noCrossing)
  have cut : CutState l b (ds ++ turns) H :=
    ⟨source.launch, ⟨now.heap, source.heap.base, fixed, k, paid⟩, source.closed.travel ⟨turns, rfl⟩ span.noEntry,
      budget, now.files, now.kernel, reentry, saved, now.shutdown, fun _ => now.tid, fun _ => now.aux, extra⟩
  exact ⟨⟨⟨⟨⟨ds ++ turns, span.exhausted, rfl⟩, current, user, pc⟩, layout, now.safe⟩,
    ⟨ds ++ turns, H, span.exhausted, rfl, cut⟩, now.files.endpoints, now.files.budget⟩, H, cut⟩

end ReturnStores
end ProvableZdr.Llama2c.Composition.CallLegs
