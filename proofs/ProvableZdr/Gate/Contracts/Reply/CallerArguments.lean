import ProvableZdr.Gate.Contracts.Reply.WriteOwner
import ProvableZdr.Gate.Contracts.Reply.IssuedWrite

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

private abbrev argRegs : List Syntax.Reg := [.rdi,.rsi,.rdx]

def writeNextPC (pc : BitVec 64) : BitVec 64 :=
  pc + if pc = 0x400169 then 5 else 3

private theorem registers_of_effect {h s pc bytes} {i : StepInputs} {eff : KernelState → X86Proofs.Effect}
    (m : Control.MachineControl h s) (active : Control.selected s) (ip : s.RIP = pc)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (region : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (free : refusalFree bytes = true) (short : bytes.length < 2^32)
    (step : StepEffectAt i.tsc i.pageFaultPresent (fun s => s.RIP = pc) (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent (fun s => s.RIP = pc) (codeRange pc bytes) eff)
    (next : ∀ t, (eff t).rip = writeNextPC pc)
    (external : ∀ t (k : KernelState), (applyWrites k (eff t).writes).external = k.external)
    (keep : ∀ s, Component.reg 7 ∉ (eff s).components ∧ Component.reg 6 ∉ (eff s).components ∧ Component.reg 2 ∉ (eff s).components) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = writeNextPC s.RIP ∧
      u.external = s.external ∧ ∀ r ∈ argRegs, u.regValue r = s.regValue r := by
  obtain ⟨task,live,_⟩ := m.user active
  have ready := (m.gateAt active (ip ▸ region.1) (ip ▸ region.2.1)).ready (ip ▸ region.2.2) i
  have fetch := m.fetch active text
  obtain ⟨enc,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from ip ▸ fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v,ran,_,held,stored⟩ := engineStep_of_stepExact s pid1 task i live ready step exactly fetch ip
    (refusal_of_codeAt s bytes free enc low)
  refine ⟨v,ran,ip ▸ held.rip.trans (next _),stored.trans (external _ _),?_⟩
  intro r member
  simp only [argRegs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact held.agrees.agree (.reg 7) (keep _).1 rfl
  · exact held.agrees.agree (.reg 6) (keep _).2.1 rfl
  · exact held.agrees.agree (.reg 2) (keep _).2.2 rfl

local macro "arg_row " off:num "," bytes:term "," len:num "," step:term "," exactStep:term : tactic =>
  `(tactic|
    (apply registers_of_effect ‹Control.MachineControl _ _› ‹Control.selected _› ‹_ = _›
       (bytes := $bytes)
       (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
             (by simp [Img.sections]) $off $len <;> decide +kernel)
       (by decide +kernel) (by decide) (by decide)
       (StepEffectAt.of_model $step _ _) (StepExactAt.of_model $exactStep _ _) (fun _ => rfl) (fun _ _ => rfl)
     intro t
     refine ⟨?_,?_,?_⟩ <;> simp <;> decide))

/-- The four measured instructions before the write SYSCALL retain all three
caller arguments. The register-only instructions execute under the real gate
machine and the actual step inputs. -/
theorem write_argument_run {h s} (machine : Control.MachineControl h s)
    (selected : Control.selected s) (site : s.RIP ∈ writePrelude.sites) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = writeNextPC s.RIP ∧
      u.external = s.external ∧ ∀ r ∈ argRegs, u.regValue r = s.regValue r := by
  change s.RIP ∈ [0x400160,0x400163,0x400166,0x400169] at site
  simp only [List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with pc | pc | pc | pc
  · arg_row 0x160, [0x45,0x31,0xd2], 3,
      (xor_r32_r32_rex_effect_step 0x400160 0x45 0xd2 (by decide) (by decide)),
      (xor_r32_r32_rex_effect_exact 0x400160 0x45 0xd2 (by decide) (by decide))
  · arg_row 0x163, [0x45,0x31,0xc0], 3,
      (xor_r32_r32_rex_effect_step 0x400163 0x45 0xc0 (by decide) (by decide)),
      (xor_r32_r32_rex_effect_exact 0x400163 0x45 0xc0 (by decide) (by decide))
  · arg_row 0x166, [0x45,0x31,0xc9], 3,
      (xor_r32_r32_rex_effect_step 0x400166 0x45 0xc9 (by decide) (by decide)),
      (xor_r32_r32_rex_effect_exact 0x400166 0x45 0xc9 (by decide) (by decide))
  · arg_row 0x169, [0xb8,1,0,0,0], 5,
      (mov_r32_imm32_effect_step 0x400169 0xb8 (by decide) 1),
      (mov_r32_imm32_effect_exact 0x400169 0xb8 (by decide) 1)

private theorem write_arguments_step {h s i u es} (machine : Control.MachineControl h s)
    (selected : Control.selected s) (site : s.RIP ∈ writePrelude.sites)
    (ran : Engine.step P s (.run i) = .next u es) :
    ∀ r ∈ argRegs, u.regValue r = s.regValue r := by
  obtain ⟨v,actual,_,_,args⟩ := write_argument_run machine selected site i
  cases (Step.Result.next.inj (actual.symm.trans ran)).1
  exact args

private def ArgAt (s : KernelState) (r : Syntax.Reg) (x : BitVec 64) : Prop :=
  ∃ ctx, Control.scrubContext s = some ctx ∧ ctx.get r = x

private theorem arguments_on_path {s body t frame r x} (path : DispatcherPath s body t)
    (machine : ∀ e ∈ body, ∃ past, Control.MachineControl past e.before)
    (sites : ∀ e ∈ body, ∀ pc, parentInstruction e = some pc → pc ∈ writePrelude.sites)
    (peers : ∀ e ∈ body, WrapperPeer frame e) (reg : r ∈ argRegs) (initial : ArgAt s r x) : ArgAt t r x := by
  induction path with
  | nil => exact initial
  | @cons s d u events rest t step _ _ ih =>
    let e : Edge := ⟨s,d,u,events⟩
    apply ih (fun z mem => machine z (List.mem_cons_of_mem _ mem))
      (fun z mem => sites z (List.mem_cons_of_mem _ mem)) (fun z mem => peers z (List.mem_cons_of_mem _ mem)) _
    obtain ⟨ctx,found,value⟩ := initial
    cases recorded : parentInstruction e with
    | none => exact ⟨ctx,(peers e List.mem_cons_self recorded).1.trans found,value⟩
    | some pc =>
      obtain ⟨i,choice,sel,ip⟩ := parentInstruction_source recorded
      have actual : Engine.step P s (.run i) = .next u events := choice ▸ step
      obtain ⟨_,m⟩ := machine e List.mem_cons_self
      cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans found)
      have atPC : s.RIP ∈ writePrelude.sites := ip ▸ sites e List.mem_cons_self pc recorded
      obtain ⟨_,_,row⟩ := writePrelude.frame _ atPC
      have ext := (row.frame m sel rfl actual).2.2
      have selected : Control.selected u := by simpa only [Control.selected,ext] using sel
      exact ⟨_,Control.activeContext selected.1 selected.2,(write_arguments_step m sel atPC actual r reg).trans value⟩

/-- The descriptor, buffer and count saved by this SYSCALL come from the original CALL.
The packet consumer obtains this same entry from the reply or blocked retry. -/
theorem write_caller_arguments {h : List Edge} {edge issue : Edge} {entry earlier delay w}
    {pre i s u body}
    (source : Invariant installed h edge.before w)
    (span : EntryInterval h entry earlier issue delay)
    (history : earlier = pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body)
    (sel : Control.selected s) (ordinary : Ordinary pid1 s i u)
    (direct : gateCallLength s.RIP.toNat = some 5)
    (visible : body.filterMap parentInstruction = writePrelude.sites)
    (peer : ∀ e ∈ body, WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e)
    (record : parentInstruction issue = some writePrelude.issue) :
    (Engine.syscallArguments entry.context).arg1 = s.regValue .rdi ∧
    (Engine.syscallArguments entry.context).arg2 = s.regValue .rsi ∧
    (Engine.syscallArguments entry.context).arg3 = s.regValue .rdx := by
  obtain ⟨j,choice,active,pc⟩ := parentInstruction_source record
  have argument := (span.issued source .write choice active pc).2
  rw [argument]
  let push : Edge := ⟨s,.run i,u,[]⟩
  obtain ⟨cur,prev⟩ := source.prefix earlier.length issue (by simp [span.split])
  have archived : Invariant installed earlier issue.before cur := by simpa [span.split] using prev
  have before : Invariant installed (pre ++ push :: body) issue.before cur := history ▸ archived
  obtain ⟨_,callSrc⟩ := before.prefix pre.length push (by simp)
  obtain ⟨row,_,atCall,_⟩ := gateCallSite_of_length direct
  have m := callSrc.endpoint.refined.machine
  have tables := (row.push m sel atCall ordinary.step).2.2.1
  have next : Control.selected u := ⟨(tables.project KernelData.current (fun _ _ => rfl)).trans sel.1,
    (tables.project (fun k => k.task? pid1) (fun _ _ => rfl)) ▸ sel.2⟩
  have regs (r : Syntax.Reg) (gr : r ∈ argRegs) : issue.before.regValue r = s.regValue r := by
    have start : u.regValue r = s.regValue r := by
      have one := row.register m sel atCall ordinary.step
      simp only [argRegs,List.mem_cons,List.not_mem_nil,or_false] at gr
      rcases gr with rfl | rfl | rfl
      · exact one 7 (by decide)
      · exact one 6 (by decide)
      · exact one 2 (by decide)
    have machines (e) (mem : e ∈ body) : ∃ h, Control.MachineControl h e.before := by
      obtain ⟨n,atIndex⟩ := List.getElem?_of_mem (List.mem_append_right pre (List.mem_cons_of_mem push mem))
      obtain ⟨_,found⟩ := before.prefix n e atIndex
      exact ⟨_,found.endpoint.refined.machine⟩
    have last := arguments_on_path (last_segment (e := push) before.reached).2 machines
      (fun e mem pc ran => visible ▸ List.mem_filterMap.mpr ⟨e,mem,ran⟩) peer gr
      ⟨_,Control.activeContext next.1 next.2,start⟩
    obtain ⟨ctx,found,equal⟩ := last
    cases Option.some.inj ((Control.activeContext active.1 active.2).symm.trans found)
    exact equal
  exact ⟨regs .rdi (by decide),regs .rsi (by decide),regs .rdx (by decide)⟩

end ProvableZdr.Gate.Contracts.Reply
