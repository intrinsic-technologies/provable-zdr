import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Main.StartupLegs.Launch
import ProvableZdr.Mallocng.LaunchSys
import ProvableZdr.Llama2c.Launch.Foreign.Stack
import ProvableZdr.Llama2c.Main.Startup.Tables
import ProvableZdr.Llama2c.Main.Argv.Stack

/-! # The composition's `launch` hole: `Concrete.LaunchFacts l` at every launch -/

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c Mallocng
open LinuxUserPrelude (readExecutable LoadedWith)
open Musl.Stdio (FileRep field Callbacks ReadBounds WriteBounds)
open Musl.Stdio.LaunchImage (DataAtLaunch)

private theorem loadedV5 (l : Launch) : LoadedWith Spec.P Llama2c.Img.elfBytes Llama2c.input l.launch l.initial l.tid :=
  (startupLaunch l).loaded

/-- The allocator's kernel facts at launch (`heapSys_atLaunch`). -/
theorem kernelStoreAtLaunch (l : Launch) : KernelStore l.initial := by
  have sys := heapSys_atLaunch (loadedV5 l)
  obtain ⟨sp, sel, ok⟩ := sys.space
  exact ⟨sys.ready.kvm, sys.ready.noHandler, ⟨sp, sel, ok.1, ok.2⟩, sys.process, sys.allocated.files,
    sys.allocated.mapped, sys.files⟩

/-- The launch's foreign ranges, for the loader choice `heapEnv` names. -/
theorem foreignMapped (l : Launch) : RangesMapped l.initial.external (heapEnv l).foreign := by
  obtain ⟨read, possible, ok⟩ := l.ok.loaded.choose_spec.choose_spec
  have segs := Launch.Foreign.staticMapped (loadedV5 l)
  have stack := Launch.Foreign.stackMapped possible ok (engineStatic read)
  intro x hx
  simp only [heapEnv, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h
  all_goals first
    | exact segs x (by subst h; decide)
    | exact stack x (by subst h; exact List.mem_singleton.mpr rfl)

/-- The empty heap's invariant and injectivity at launch (`heapInv_atLaunch`). -/
theorem heapAtLaunch (l : Launch) :
    HeapInv (heapEnv l) l.initial.external (firstHeap l) ∧ Injective l.initial.external (fun _ => True) :=
  heapInv_atLaunch (loadedV5 l) (heapEnv l) rfl (foreignMapped l)

/-- The shutdown words at launch, from the ELF data image. -/
theorem exitReadsAtLaunch (l : Launch) : CallLegs.ExitReads l.initial.external := by
  have data := Musl.Stdio.LaunchImage.dataAtLaunch (loadedV5 l)
  refine ⟨⟨(data.access _ 8 (by decide) (by decide)).1, (data.load _ 64 (by decide) (by decide)).trans (by decide +kernel)⟩,
    ⟨(data.access _ 8 (by decide) (by decide)).1, (data.load _ 64 (by decide) (by decide)).trans (by decide +kernel)⟩,
    ⟨(data.access _ 4 (by decide) (by decide)).1, (data.load _ 32 (by decide) (by decide)).trans (by decide +kernel)⟩,
    (data.access _ 4 (by decide) (by decide)).1, (data.access _ 1 (by decide) (by decide)).1⟩

private theorem staticFile {k : KernelData} (data : DataAtLaunch k) (p : BitVec 64) (kind : Musl.Stdio.FileKind)
    (slot : (p = Musl.Stdio.stdin ∧ kind = .stdin) ∨ (p = Musl.Stdio.stdout ∧ kind = .stdout) ∨
      (p = Musl.Stdio.stderr ∧ kind = .stderr)) : FileRep k p kind := by
  rcases slot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor
  all_goals first
    | exact (data.access _ _ (by decide) (by decide)).1
    | exact (data.access _ _ (by decide) (by decide)).2
    | (simp (disch := decide) only [Callbacks, ReadBounds, WriteBounds, field, data.load] <;> decide +kernel)
    | decide +kernel

/-- The stable FILE representation at launch: the static FILEs from the ELF image, no heap FILE,
    the whole Llama2c.stdin pipe unread, and nothing written or buffered. -/
theorem filesAtLaunch (l : Launch) : StdioInv l l.initial (firstHeap l) := by
  have data := Musl.Stdio.LaunchImage.dataAtLaunch (loadedV5 l)
  have noFiles : memLoad l.initial.external 0x4177c0 64 = 0 :=
    (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)
  obtain ⟨_, _, _, _, queued, _⟩ := l.ok.queues
  refine ⟨staticFile data _ _ (.inl ⟨rfl, rfl⟩), staticFile data _ _ (.inr (.inl ⟨rfl, rfl⟩)),
    staticFile data _ _ (.inr (.inr ⟨rfl, rfl⟩)), ?_, ?_, ?_, ?_, data.access _ _ (by decide) (by decide),
    ⟨[], noFiles, by simp, by simp, by simp, by simp, by simp, by simp⟩,
    ⟨0, Nat.zero_le _, by simp [queued]⟩, ?_, initialPipeFrame l, ?_, noFiles, rodataAtLaunch l,
    gotFdopenAtLaunch l⟩
  · intro pair member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(data.access _ _ (by decide) (by decide)).1,
        (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩
  all_goals first
    | exact ⟨(data.access _ _ (by decide) (by decide)).1,
        (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩
    | skip
  · intro flag
    exfalso; apply flag
    simp (disch := decide) only [field, data.load]
    decide +kernel
  · apply initialCutCharge l
    all_goals
      simp (disch := decide) only [stdoutPending, stderrPending, filePending, data.load]
      decide +kernel

/-- The loader's auxiliary vector at launch, apart from ctx, the TLS errno word and (no) heap regions. -/
theorem auxvAtLaunch (l : Launch) : Auxv l.initial (firstHeap l) (launchAuxv l) := by
  have h := startupLaunch l
  obtain ⟨a, t⟩ := ProvableZdr.Llama2c.Main.Startup.tablesAtLaunch h
  obtain ⟨high, _, _⟩ := ProvableZdr.Llama2c.Main.Argv.stackAtLaunch h
  have ptr : launchAuxv l = ProvableZdr.Llama2c.Main.Startup.auxp (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial) := rfl
  rw [ptr]
  have range := t.range
  have count := t.count
  refine ⟨a, by rw [count]; decide, t.vector, fun e he k => (t.random e he k).2, ?_⟩
  intro r hr
  simp only [firstHeap, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  have raw : 0x425de8 ≤ (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat := high
  have k1 : BitVec.toNat (4289536 : BitVec 64) = 4289536 := rfl
  have k2 : BitVec.toNat (4292780 : BitVec 64) = 4292780 := rfl
  have above : ∀ x : BitVec 64, (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat ≤ x.toNat →
      Llama2c.NumDisjoint (x, 8) r := by
    intro x lo
    rcases hr with rfl | rfl <;> right <;>
      simp only [ctxAddr, ctxSize] <;> omega
  refine ⟨by rcases hr with rfl | rfl <;> simp [Llama2c.NumDisjoint, ctxAddr, ctxSize], ?_,
    fun e he k => above _ (t.random e he k).1⟩
  have vec : (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat ≤
      (ProvableZdr.Llama2c.Main.Startup.auxp (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial)).toNat := by
    simp only [ProvableZdr.Llama2c.Main.Startup.auxp]
    rw [BitVec.toNat_add]
    have k3 : BitVec.toNat (120 : BitVec 64) = 120 := rfl
    have : (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat + 464 ≤ Memory.userLimit := range
    unfold Memory.userLimit at this
    omega
  rcases hr with rfl | rfl <;> right <;> simp only [ctxAddr, ctxSize] <;> omega

/-- **The composition's `launch` hole.** Every launch supplies the facts at its initial state. -/
theorem launchFacts (l : Launch) : LaunchFacts l :=
  ⟨KernelFacts.atLaunch l (kernelStoreAtLaunch l), (heapAtLaunch l).1, (heapAtLaunch l).2, filesAtLaunch l,
    auxvAtLaunch l, exitReadsAtLaunch l⟩

end ProvableZdr.Llama2c.Composition.Concrete
