import ProvableZdr.Linux.LoaderImage
import ProvableZdr.Spec.Llama2c.TtyLaunch
import LinuxUserProofs.VM.LoadFiles

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec.Llama2c

/-- The loader's image, with or without an interpreter, maps no inherited backing page:
the interpreter's segments are mapped over fresh pages after the executable's. -/
private theorem image_inherited (program : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (interpreter : Option Interpreter) (P bp : Nat)
    (low : bp < launch.inherited.backing.nextPage) :
    ((Loader.image program input launch choice interpreter).space.pages[P]?).bind (·.backing) ≠
      some bp := by
  have main := image_inherited_backing program input launch choice
  cases interpreter with
  | none => exact main.2 P bp low
  | some ip =>
    intro found
    let mapped := program.loads.foldl (fun s segment => mapSegment program s
      (segment.shift (bias program choice))) (stackImage program input launch choice)
    have next : bp < mapped.backing.nextPage := Nat.lt_of_lt_of_le low main.1
    have old := foldl_low_backing ip.elf
      (ip.elf.loads.map (·.shift (choice.interpreterBias.getD 0))) mapped P bp next
      (by rw [List.foldl_map]; exact found)
    exact main.2 P bp low old

/-- The loader maps only freshly allocated backing pages for the executable,
    BSS and stack. Each inherited inode is physically separate from those mappings. -/
theorem pagesUnmappedOfLoaded {elf : Prelude.Bytes.Chunked} {initial tid launch input}
    (h : LinuxUserPrelude.LoadedWith Spec.P elf input launch initial tid) (x pg off : Nat)
    (member : pg ∈ initial.external.fileSystem.pages) :
    Memory.location (Memory.space initial.external) x ≠ some (pg,off) := by
  obtain ⟨program,choice,_,_,loaded⟩ := h
  have below := inherited_pages_allocated_of_load loaded
  obtain ⟨interpreter, built⟩ := load_eq_build program input launch choice tid loaded
  rw [built] at member ⊢
  have sp : Memory.space (Loader.build Spec.P program input launch choice tid interpreter).external =
      (Loader.image program input launch choice interpreter).space := by
    obtain ⟨task, htask, _, hspace, _⟩ := build_task program input launch choice tid interpreter
    simp only [Memory.space, KernelData.currentSpace?, KernelData.currentTask?, build_current,
      Option.bind_some, htask, hspace]
    rfl
  rw [sp,location_eq_backingPage]
  intro loc
  obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp loc
  cases (congrArg Prod.fst eq : q=pg)
  obtain ⟨d,hd,back⟩ := backingPage_page hq
  rw [Std.TreeMap.get?_eq_getElem?] at hd
  exact image_inherited program input launch choice interpreter _ pg
    (of_decide_eq_true (List.all_eq_true.mp below pg member)) (by rw [hd]; exact back)

theorem launchPagesUnmapped {elf initial tid launch input body sys user tty ckpt tok}
    (h : L2LaunchFor elf initial tid launch input body sys user tty ckpt tok) (x pg off : Nat)
    (member : pg ∈ initial.external.fileSystem.pages) :
    Memory.location (Memory.space initial.external) x ≠ some (pg,off) :=
  pagesUnmappedOfLoaded h.loaded x pg off member

/-- Before checkpoint mmap, none of the inherited inode pages is mapped
    in the current address space, including at an anonymous virtual address. -/
def InodesUnmapped (m : KernelData) : Prop :=
  ∀ x page off, page∈m.fileSystem.pages → Memory.location (Memory.space m) x≠some (page,off)

theorem InodesUnmapped.atLaunch {elf initial tid launch input body sys user tty ckpt tok}
    (h : Spec.Llama2c.L2LaunchFor elf initial tid launch input body sys user tty ckpt tok) :
    InodesUnmapped initial.external := launchPagesUnmapped h

theorem InodesUnmapped.of_view {m k} (h : InodesUnmapped m)
    (view : Memory.space k=Memory.space m) (fs : k.fileSystem=m.fileSystem) : InodesUnmapped k :=
  fun x page off member => view ▸ h x page off (fs ▸ member)

theorem InodesUnmapped.of_loaded {elf : Prelude.Bytes.Chunked} {initial tid launch input}
    (h : LinuxUserPrelude.LoadedWith Spec.P elf input launch initial tid) :
    InodesUnmapped initial.external := pagesUnmappedOfLoaded h

end ProvableZdr.Llama2c.ReadCheckpoint
