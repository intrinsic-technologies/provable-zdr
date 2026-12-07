import ProvableZdr.Llama2c.Main.StartupLegs.Launch
import ProvableZdr.Llama2c.Main.Boot
import LinuxUserProofs.VM.LoadStack
import LinuxUserProofs.VM.LoadArgs
import LinuxUserProofs.VM.ImagePages
import LinuxUserProofs.Memory.Regions
import ProvableZdr.Linux.LoaderImage
import ProvableZdr.Llama2c.Launch.Foreign.Segments

/-! # The stack below the initial stack pointer is zero at launch

The loader maps the stack with `clearPages` and writes its strings and tables at or above the
entry stack pointer. The four segment maps take other pages and fresh backing pages, so every
stack byte below the entry stack pointer reads zero at launch. -/

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c
open LinuxUserPrelude (readExecutable LoadedWith)
open LinuxUserProofs.Memory.Regions

private theorem placeDown_ge (top : Nat) :
    ∀ (strings : List (List UInt8)) (a : Nat), a ∈ (placeDown top strings).1 → (placeDown top strings).2 ≤ a
  | [], a, h => by simp [placeDown] at h
  | s :: rest, a, h => by
    have ih := placeDown_ge top rest
    change a ∈ ((placeDown top rest).2 - (s.length + 1)) :: (placeDown top rest).1 at h
    change (placeDown top rest).2 - (s.length + 1) ≤ a
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.sub_le _ _) (ih a h)

variable {program : Executable} {launch : Loader.Launch} {choice : Choice}

/-- Every run the loader writes to the stack starts at or above the entry stack pointer. -/
private theorem runs_above (input : Input) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) :
    let l := layout program input launch choice
    ∀ run ∈ ((([(input.execfn, l.execfn)] ++ input.envp.zip l.envp ++ l.arguments.zip l.argv).map
        fun (string, address) => (address - l.bottom, string ++ [0])) ++
      [(l.platform - l.bottom, platformName ++ [0]), (l.random - l.bottom, choice.random),
        (l.stackPointer - l.bottom, l.table.flatMap LinuxUser.Loader.word)]),
      l.stackPointer - l.bottom ≤ run.1 := by
  dsimp only
  intro run member
  have tables := layout_metadata_below_strings program input launch choice hpossible hfail
  have low := layout_stackPointer_le_low program input launch choice
  have envLow : (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 ≥
      (layout program input launch choice).low := placeDown_low_le _ _
  have execLow : choice.stackTop - 8 - (input.execfn.length + 1) ≥
      (placeDown (choice.stackTop - 8 - (input.execfn.length + 1)) input.envp).2 := placeDown_low_le _ _
  rcases List.mem_append.mp member with strings | others
  · obtain ⟨⟨string, address⟩, inside, rfl⟩ := List.mem_map.mp strings
    have above : (layout program input launch choice).low ≤ address := by
      rcases List.mem_append.mp inside with front | argv
      · rcases List.mem_append.mp front with exec | env
        · obtain ⟨-, rfl⟩ := List.mem_singleton.mp exec
          change (layout program input launch choice).low ≤ choice.stackTop - 8 - (input.execfn.length + 1)
          omega
        · have := placeDown_ge _ _ _ (List.of_mem_zip env).2
          change (layout program input launch choice).low ≤ address
          exact Nat.le_trans envLow this
      · exact placeDown_ge _ _ _ (List.of_mem_zip argv).2
    change (layout program input launch choice).stackPointer - (layout program input launch choice).bottom ≤ address - (layout program input launch choice).bottom
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at others
    rcases others with rfl | rfl | rfl <;> dsimp only <;> omega

/-- The stack image's bytes from the stack's bottom up to the entry stack pointer are cleared:
    every run starts at or above the entry stack pointer. -/
private theorem stackImage_below_read (program : Executable) (input : Input) (launch : Loader.Launch)
    (choice : Choice) (hpossible : choice.Possible program)
    (hfail : Loader.failure program input launch choice none = none) (a : Nat)
    (hlo : (layout program input launch choice).bottom ≤ a)
    (hhi : a < (layout program input launch choice).stackPointer) :
    (stackImage program input launch choice).backing.read
        (launch.inherited.backing.nextPage +
          (a / BackingStore.pageSize - (layout program input launch choice).bottom / pageSize))
        (a % BackingStore.pageSize) = 0 := by
  have hb := layout_bottom_mod program input launch choice hpossible
  have ht := layout_top_mod program input launch choice hpossible
  have hsp := layout_stackPointer_lt program input launch choice hpossible
  have above := runs_above (program := program) (launch := launch) (choice := choice) input hpossible hfail
  unfold stackImage mapFresh
  dsimp only [BackingStore.allocate]
  rw [read_writeRegions_outside _ _ _ (Nat.mod_lt _ (by decide))]
  · apply read_clearPages_inside _ _ _ _ _ (Nat.mod_lt _ (by decide))
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega
  · intro run member
    left
    have := above run member
    simp only [Loader.pageSize, BackingStore.pageSize] at *
    omega

/-- In a state the loader builds, a stack byte below the entry stack pointer is zero. -/
private theorem byte_below_of_load {input : Input} {tid : Tid} {s : KernelState}
    (hpossible : choice.Possible program)
    (hload : Loader.load Machine.Profile.platform program input launch choice tid = .ok s)
    (static : program.interpreterHeader = none) (a : BitVec 64) (hlo : (layout program input launch choice).bottom ≤ a.toNat)
    (hhi : a.toNat < (layout program input launch choice).stackPointer) :
    memByte s.external a = 0 := by
  have hs := load_ok_eq_build hload static
  have hfail := (load_ok hload static).1
  have hsp := layout_stackPointer_lt program input launch choice hpossible
  have htop : (layout program input launch choice).top = choice.stackTop := rfl
  have hstack := hpossible.stackBelow
  have hbelow : choice.stackTop < Memory.userLimit := by
    simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
      Memory.userLimit, BackingStore.pageSize] at hstack ⊢
    omega
  have hcur : s.external.currentSpace? = some (Loader.image program input launch choice none).space := by
    rw [hs]
    exact ProvableZdr.Linux.build_currentSpace program input launch choice tid
  rw [memByte_kernel _ _ (by omega)]
  simp only [Memory.space, hcur, Option.getD_some]
  have hbacking := build_backing Machine.Profile.platform program input launch choice tid
  rw [← hs] at hbacking
  rw [hbacking, image_stack_byte program input launch choice hpossible hfail a.toNat hlo (by omega)]
  exact stackImage_below_read program input launch choice hpossible hfail a.toNat hlo hhi

/-- The loader's stack geometry at a release launch, for any program and choice of its load: the
    initial stack pointer is the layout's, the stack's bottom lies at least 64 KiB below it, and
    it lies above the ELF image by more than 64 KiB and below the stack's top. -/
theorem stackGeometry {s : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Input}
    {p : Executable} {ch : Choice}
    (h : Launch.Startup Llama2c.elfBytes s tid launch input) (read : readExecutable Llama2c.Img.elfBytes = .ok p)
    (possible : ch.Possible p) (load : Loader.load Spec.P p input launch ch tid = .ok s) :
    (ProvableZdr.Llama2c.Main.Boot.initialRsp s).toNat = (layout p input launch ch).stackPointer ∧
      (layout p input launch ch).bottom + 65536 ≤ (layout p input launch ch).stackPointer ∧
      0x41a000 + 65536 ≤ (layout p input launch ch).stackPointer ∧
      (layout p input launch ch).stackPointer < (layout p input launch ch).top ∧
      (layout p input launch ch).top < 2 ^ 64 := by
  have static := elf_static read
  have fail := (load_ok load static).1
  have lower := layout_stackPointer_lower p input launch ch possible fail
  have top := possible.stackBelow
  have random := possible.stackRange
  simp only [taskSize, Syscalls.Memory.Range.taskSize, AddressSpace.userAddressLimit,
    BackingStore.pageSize, stackRandomPages, pageSize] at top random
  have spTop : (layout p input launch ch).stackPointer < ch.stackTop :=
    layout_stackPointer_lt p input launch ch possible
  have topEq : (layout p input launch ch).top = ch.stackTop := rfl
  have rawEq : ProvableZdr.Llama2c.Main.Boot.initialRsp s = BitVec.ofNat 64 (layout p input launch ch).stackPointer := by
    show (Machine.ThreadContext.capture s).get .rsp = _
    rw [load_ok_eq_build load static, build_capture]; rfl
  have nat : (ProvableZdr.Llama2c.Main.Boot.initialRsp s).toNat = (layout p input launch ch).stackPointer := by
    rw [rawEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have img : Memory.space s.external = (Loader.image p input launch ch none).space := by
    rw [load_ok_eq_build load static]
    simp only [Memory.space, ProvableZdr.Linux.build_currentSpace, Option.getD_some]
  obtain ⟨_, _, sp, cur, mapped⟩ := h.stack
  have select : Memory.space s.external = sp := by simp only [Memory.space, cur, Option.getD_some]
  have bot : (layout p input launch ch).bottom + 65536 ≤ (layout p input launch ch).stackPointer := by
    apply Nat.le_of_not_lt
    intro out
    obtain ⟨mp, hit, _⟩ := mapped 0 (by decide)
    change sp.mappingAt? ((ProvableZdr.Llama2c.Main.Boot.initialRsp s).toNat - 65536 + 0) = some mp at hit
    rw [← select, img, nat] at hit
    have gap := ProvableZdr.Linux.image_gap_unmapped p input launch ch possible fail 0x419000
      (Launch.Foreign.segmentEnd read ch) ((layout p input launch ch).stackPointer - 65536 + 0)
      (by omega) (by omega)
    rw [gap] at hit
    cases hit
  exact ⟨nat, bot, by omega, by omega, by omega⟩

/-- **The stack below the initial stack pointer is zero at a release launch.** The stack's bottom
    lies at least the advertised 64 KiB below the initial stack pointer, and every byte from it up
    to the initial stack pointer reads zero. -/
theorem stackZeroBelow {s : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Input}
    (h : Launch.Startup Llama2c.elfBytes s tid launch input) :
    ∃ bottom, bottom + 65536 ≤ (ProvableZdr.Llama2c.Main.Boot.initialRsp s).toNat ∧
      ∀ a : BitVec 64, bottom ≤ a.toNat → a.toNat < (ProvableZdr.Llama2c.Main.Boot.initialRsp s).toNat →
        memByte s.external a = 0 := by
  obtain ⟨p, ch, read, possible, load⟩ := h.loaded
  obtain ⟨nat, bot, -, -, -⟩ := stackGeometry h read possible load
  refine ⟨(layout p input launch ch).bottom, by rw [nat]; exact bot, fun a lo hi => ?_⟩
  rw [nat] at hi
  exact byte_below_of_load possible load (elf_static read) a lo hi

/-- A load whose bytes all read zero is zero. -/
theorem memLoad_zero {σ : Type} [X86.Machine.PhysicalMemory σ] (m : σ) (addr : BitVec 64) (n : Nat)
    (zero : ∀ i < n / 8, memByte m (addr + BitVec.ofNat 64 i) = 0) : memLoad m addr n = 0 := by
  unfold memLoad
  suffices ∀ is : List Nat, (∀ i ∈ is, i < n / 8) →
      is.foldl (fun acc i => acc ||| (BitVec.ofNat n (memByte m (addr + BitVec.ofNat 64 i)).toNat <<< (8 * i))) 0 = 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro is
  induction is with
  | nil => intro _; rfl
  | cons i rest ih =>
    intro hall
    rw [List.foldl_cons, zero i (hall i (List.mem_cons_self ..))]
    simp only [UInt8.toNat_zero, BitVec.ofNat_eq_ofNat, BitVec.zero_shiftLeft, BitVec.or_self]
    exact ih (fun j hj => hall j (List.mem_cons_of_mem _ hj))

/-- The launch's stack below the initial stack pointer reads zero, from at least 64 KiB below. -/
theorem stackZeroBelowAtLaunch (l : Launch) :
    ∃ bottom, bottom + 65536 ≤ (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat ∧
      ∀ a : BitVec 64, bottom ≤ a.toNat → a.toNat < (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat →
        memByte l.initial.external a = 0 :=
  stackZeroBelow (startupLaunch l)

/-- Every byte of the 64 KiB window below the initial stack pointer reads zero at launch. -/
theorem stackWindowZeroAtLaunch (l : Launch) (a : BitVec 64)
    (lo : (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat ≤ a.toNat + 65536)
    (hi : a.toNat < (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat) :
    memByte l.initial.external a = 0 := by
  obtain ⟨bottom, room, zero⟩ := stackZeroBelowAtLaunch l
  exact zero a (by omega) hi

/-- Every load inside the 64 KiB window below the initial stack pointer reads zero at launch. -/
theorem stackLoadZeroAtLaunch (l : Launch) (a : BitVec 64) (n : Nat)
    (lo : (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat ≤ a.toNat + 65536)
    (hi : a.toNat + n / 8 ≤ (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat) :
    memLoad l.initial.external a n = 0 := by
  apply memLoad_zero
  intro i hin
  have bound := (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).isLt
  have sum : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact stackWindowZeroAtLaunch l _ (by omega) (by omega)

/-- The argv and chat sentinel bytes at `initialRsp - 2753` and `initialRsp - 2241` read zero at
    launch. -/
theorem stackSentinelsAtLaunch (l : Launch) :
    memLoad l.initial.external (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial - 2753) 8 = 0 ∧
      memLoad l.initial.external (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial - 2241) 8 = 0 := by
  obtain ⟨bottom, room, _⟩ := stackZeroBelowAtLaunch l
  have k1 : (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial - 2753).toNat =
      (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat - 2753 := by bv_omega
  have k2 : (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial - 2241).toNat =
      (ProvableZdr.Llama2c.Main.Boot.initialRsp l.initial).toNat - 2241 := by bv_omega
  exact ⟨stackLoadZeroAtLaunch l _ 8 (by omega) (by omega),
    stackLoadZeroAtLaunch l _ 8 (by omega) (by omega)⟩

end ProvableZdr.Llama2c.Composition.Concrete
