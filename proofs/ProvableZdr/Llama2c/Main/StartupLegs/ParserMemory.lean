import ProvableZdr.Llama2c.Main.StartupLegs.ParserSaved
import ProvableZdr.Llama2c.Main.StartupLegs.ParserLayout
import ProvableZdr.Llama2c.Main.StartupLegs.ParserHeap
import ProvableZdr.Llama2c.Main.StartupLegs.ModeLiterals
import ProvableZdr.Llama2c.Main.StartupLegs.ParsedArguments
import ProvableZdr.Llama2c.Main.StartupLegs.ParsedExpiry
import ProvableZdr.Llama2c.Main.StartupLegs.Sentinels
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.CommonCut

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c Mallocng ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.BuildTokenizerSampler Musl.Stdio Spec Concrete CallLegs

private theorem noOutputOfPristine {l s} (h : Pristine l s) : NoOutputYet l s := by
  have charge := h.output
  exact ⟨List.length_eq_zero_iff.mp (by omega),by omega,by omega⟩

/-- Memory facts at the terminal register bank before replaying its timer
    notifications. The first heap has no regions or allocations. -/
theorem Parsing.memory {l ds H} (a : Parsing l ds H) {w m} (parsed : Argv.At a.call 5 w m)
    (z : KernelState) (regs : ParsedRegisters l z a.call) {turns}
    (prefix_ : OutsidePrefix l ds turns)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 a.call.rsp 32712 56)
    (zero : (Memory.space l.initial.external).mappingAt? 0 = none)
    (anon : ∀ x mp pg, (Memory.space l.initial.external).mappingAt? x = some mp →
      mp.kind.filePage? = some pg → False) :
    ParsedMemory l (ds++turns) H {z with external := m} := by
  have first : H = firstHeap l := a.cut.budget
  subst H
  let s := atPrefix l ds
  let B := Argv.sp a.call
  let dest := {z with external := m}
  have slot : MainSlot l ds (firstHeap l) s := a.cut.extra
  have f := parsed.writes.frame
  have frame : KeptBytes s.external m (Argv.ranges a.call 5) := a.store ▸ f
  have space : Memory.space m = Memory.space l.initial.external := frame.space.trans slot.space
  obtain ⟨back,write⟩ := frame.eq
  have store : dest.external = {s.external with backing := dest.external.backing} := by
    change m = {s.external with backing := m.backing}
    rw [write]
  have range := Argv.rangeBounds a.call (by have := a.geometry.lower; omega) (n:=5) (by decide)
  have upper := a.geometry.upper
  have limit := argvLimit a.geometry
  have bottom := layout.stackBase
  have static (p : BitVec 64) (n : Nat) (lo : p.toNat+n/8 ≤ 0x419000) :
      memLoad m p n = memLoad s.external p n := by
    apply frame.load_disj (a.store ▸ a.geometry.injective) (Nat.le_trans lo (by decide))
    intro r hr
    obtain ⟨low,high⟩ := range r hr
    exact ⟨by have end_ := a.geometry.args.range; omega,.inl (by change p.toNat+n/8 ≤ r.1.toNat; omega)⟩
  have stdio := BuildTokenizerSampler.streamsOnMain (z:=dest) a.cut.files a.cut.files.noFiles store static
  have paths := parsedArguments (l:=l) a.geometry parsed (BuildTokenizerSampler.modeLiterals stdio.rodata)
  obtain ⟨checkpoint,tokenizer,mode,high,user,system⟩ := paths
  have window := parsedHeapWindow a.geometry parsed a.stack (a.store.symm ▸ slot.heapHere)
  have heap := parsedHeap window layout space mode high
  have aux : B+968 = a.call.rsp := by unfold B Argv.sp; bv_omega
  have prompts := sentinelsFromMain a.geometry parsed.writes a.stack (a.store.symm ▸ slot.sentinels)
  have bf := slot.beforeChat.ofFields (static _ _ (by decide)) (static _ _ (by decide)) (static _ _ (by decide))
  have pipes (id) : Llama2c.pipeBytes dest id = Llama2c.pipeBytes s id := by
    unfold Llama2c.pipeBytes; rw [store]; rfl
  have pristine : Pristine l dest := by
    apply slot.pristine.ofFields (pipes _) (pipes _) bf.empty
    intro f hf off ho
    apply static
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ho
    rcases hf with rfl|rfl <;> rcases ho with rfl|rfl <;> decide
  have locals : MainLocalsMem l (firstHeap l) dest B :=
    ⟨mode,high,user,system,regs.fs,regs.df,aux ▸ a.aligned,
      aux ▸ (by have raw := slot.heapHere.window.low
                have size : a.call.rsp.toNat = (reg l.initial .rsp).toNat-56 :=
                  a.stack ▸ slot.heapHere.window.at_ (by decide : 56 ≤ 32768)
                omega),
      aux ▸ heap,aux ▸ layout,stdio.noFiles,prompts,bf,pristine⟩
  have unit := a.geometry.literals.unit
  have fileEq : m.fileSystem = s.external.fileSystem := by rw [write]
  have view : ParsedSlot l (ds++turns) (firstHeap l) dest := by
    have rsp : reg dest .rsp = B := regs.stack
    rw [show dest = {z with external := m} from rfl] at rsp
    refine ⟨rsp ▸ locals,regs.steps,regs.mx,rsp ▸ checkpoint,rsp ▸ tokenizer,?_,?_,?_,?_,
      prefix_.noHeapSinceLaunch slot.noHeapSinceLaunch,noOutputOfPristine pristine,?_,?_,
      (inodesUnmappedAtLaunch l).of_view space (fileEq.trans a.cut.kernel.fileSystem),
      singleSpace_kept slot.singleSpace frame,space⟩
    · change ∃ table, m.currentFileTable? = some table ∧ _
      rw [write]
      exact slot.freeFd
    · intro x mp pg found file eq
      exact anon x mp pg (space ▸ found) file
    · intro x mp pg found file eq
      exact anon x mp pg (space ▸ found) file
    · change (Memory.space m).mappingAt? 0 = none
      rwa [space]
    · change m.hostFacts.settings = _
      rw [write]
      exact slot.settings
    · exact ⟨f.readable unit.1,(static _ _ (by decide)).trans (a.store ▸ unit.2)⟩
  exact ⟨view,stdio,BuildTokenizerSampler.shutdownAfterWrites a.cut.shutdown frame static,
    (static _ _ (by decide)).trans (a.cut.tid (by decide))⟩

end ProvableZdr.Llama2c.Composition.Startup
