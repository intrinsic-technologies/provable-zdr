import ProvableZdr.Gate.CryptoBridge.AesGcm.RowStep
import ProvableZdr.Gate.CryptoBridge.AesGcm.MapFlags
import ProvableZdr.Gate.CryptoBridge.AesGcm.RawGuard
import ProvableZdr.Gate.CryptoBridge.AesGcm.Prologue
import ProvableZdr.Gate.CryptoBridge.AesGcm.Provider

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

theorem site_of_instruction {im : Text} {pc bytes} (found : im.instruction? pc = some bytes) :
    im.Site pc bytes := by
  let i := pc - im.base
  by_cases lo : im.base ≤ pc
  · by_cases hi : i < im.lengths.size
    · by_cases pos : (im.lengths.getD i).toNat ≠ 0
      · have eq := found
        simp [Text.instruction?, guard, lo, ← show i = pc - im.base from rfl, hi, pos] at eq
        exact ⟨i, hi, by dsimp [i]; omega, pos, eq.symm⟩
      · simp [Text.instruction?, guard, lo, ← show i = pc - im.base from rfl, hi, pos] at found <;> cases found
    · simp [Text.instruction?, guard, lo, ← show i = pc - im.base from rfl, hi] at found <;> cases found
  · simp [Text.instruction?, guard, lo] at found <;> cases found

/-- The process and RAM successor of an ordinary scalar instruction with its
actual frame, post-instruction register map and partial-store extension. -/
structure ScalarSuccessor (inside : Nat → Prop) (watch : BitVec 64 → Prop) (live : StatusFlag → Prop)
    (r t : RamState) (k u : KernelState) (i : StepInputs) (tid : Tid) (e : RamState → Effect)
    (ρ' : RegMap) {n} (vs : Values Value n) (v : Value) (mem' : Ram) : Prop where
  bare : Machine.step r = some (.next t)
  ordinary : Ordinary tid k i u
  cpu : Ascon.AtCPU watch t u
  ramReady : ReadyToStep t
  kernelReady : ReadyToStepAt 0 false u
  flags : SameFlags live t u
  held : (e r).Holds r t
  registers : At ρ' (vs.push v) t
  memory : ExtendsStore mem' t.external
  decodedWrites : (e r).writes = writes k i
  kernelEffect : ∃ row, AesGcmBody.table.lookup k.RIP.toNat = some row ∧ (row.effect (attemptState k i.bits)).Holds k u
  frame : FootprintFrame (writes k i) inside k u

theorem scalar_step {pc ib pre e R F cs} (spec : InstrSpec pc ib pre e R F cs)
    {row : LinkedRule aesText} (found : AesGcmBody.table.lookup pc.toNat = some row)
    (raw : RawLink pc pre) (effect : row.ramEffect = e) (transport : ScalarTransport pre e row.effect)
    {r : RamState} {small : Ram} {k : KernelState} {watch tid inside ρ ρ' outs} {n} {vs : Values Value n}
    (ip : r.RIP = pc) (guard : pre {r with external := small}) (ext : ExtendsStore small r.external)
    (acc : OperandAccess {r with external := small} k (e {r with external := small}))
    (i : StepInputs) (processGuard : row.guard (attemptState k i.bits))
    (before : Ascon.AtCPU watch r k) (incoming : SameFlags (mappedFlag ρ) r k)
    (common : CommonOutputs e cs outs vs {r with external := small} k)
    (bound : ∀ wr ∈ (e {r with external := small}).writes, ∀ a, wr.component.Covers a → inside a.toNat)
    (ref : KernelData.UserExecution k.external tid) (selected : k.external.userExecution? tid = some ref)
    (ready : ReadyToStep r) (kReady : ReadyToStepAt 0 false k) (loaded : ProgramLoaded r)
    (watched : ∀ j < row.bytes.length, watch (BitVec.ofNat 64 (pc.toNat + j)))
    (exec : ExecutableText (LinuxUserProofs.Memory.space k.external))
    (separate : SeparateBacking (LinuxUserProofs.Memory.space k.external))
    (remap : RemapOk ρ outs cs ρ') (registers : At ρ vs r)
    {code v mem'} {ix : Vector (Fin n) (Reg.operands R F).length} (ixOK : operandsOk ρ (Reg.operands R F) ix = true)
    (advance : (Op.exec pc pre e (Reg.operands R F)).eval code (vs.select ix) small = some (v,mem')) :
    ∃ t u, ScalarSuccessor inside watch (mappedFlag ρ') r t k u i tid e ρ' vs v mem' := by
  have ⟨pcEq, actual⟩ := BodyTable.at_pc found
  have rowPC : row.pc = pc := BitVec.eq_of_toNat_eq pcEq
  have site := site_of_instruction actual
  have ripK : k.RIP = pc := before.rip.symm.trans ip
  have siteK : aesText.Site k.RIP.toNat row.bytes := ripK ▸ site
  have codeK := fetch_site before loaded (ip ▸ site) (ip ▸ watched) exec
  have length := (site_extent site).2
  have positive : 0 < row.bytes.length := by
    obtain ⟨j, _, _, pos, bytes⟩ := site
    rw [bytes, Text.bytes, chunked_toListFrom_length]
    omega
  have allow := refusal_of_codeAt k row.bytes (eligible.refusal (aesGcm_eligible siteK))
    (fun j hj => (codeK _ (mem_codeRange k.RIP row.bytes j hj)).2) (codeK.below positive (by omega))
  have rawCode := ram_fetch loaded (show aesText.Site row.pc.toNat row.bytes by rw [rowPC]; exact site)
  obtain ⟨rules, barePre⟩ := raw.at_row found guard ext
  have agree := transport.projected_map spec remap ixOK guard ext acc before.direction incoming common i
  have rowEq : ∀ s, row.ramEffect s = e s := congrFun effect
  have pCode : CodeIn (codeRange row.pc row.bytes) k := (rowPC.trans ripK.symm) ▸ codeK
  have foundK : AesGcmBody.table.lookup k.RIP.toNat = some row := ripK ▸ found
  have eval : e {r with external := small} = e r := transport.ram _ _ guard ext
  obtain ⟨t, u, paired⟩ := AesGcmBody.table.ordinaryStep
    ⟨rules.ram, rules.ramExact, rules.process, rules.processExact⟩ i foundK before ref selected
    ready kReady.of_inputs rawCode pCode barePre processGuard allow ((rowEq r).symm ▸ agree)
    ((rowEq r).symm ▸ spec.isLocal.full r) (fun wr hit => bound wr (eval ▸ rowEq r ▸ hit)) separate
  have held := (rowEq r) ▸ paired.ramHeld
  have memR := paired.ramMemory
  rw [rowEq] at memR
  obtain ⟨regs', extends'⟩ := cursor_successor spec remap ixOK ip registers ext eval (common.selected eval) advance held memR
  exact ⟨t, u, paired.bare, paired.ordinary, paired.cpu, paired.ramReady, paired.kernelReady, paired.flags,
    held, regs', extends', (rowEq r) ▸ paired.decoded, ⟨_, foundK, paired.kernelHeld⟩, paired.frame⟩

theorem ScalarSuccessor.program {inside watch live r t k u i tid e ρ n} {vs : Values Value n} {v mem'}
    (step : ScalarSuccessor inside watch live r t k u i tid e ρ vs v mem') (loaded : ProgramLoaded r)
    (apart : ∀ a : BitVec 64, inside a.toNat → ¬ InProgram a) : ProgramLoaded t :=
  program_after loaded step.held (step.decodedWrites.symm ▸ step.frame.addresses) apart

end ProvableZdr.Gate.CryptoBridge.AesGcm
