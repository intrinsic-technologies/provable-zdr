import ProvableZdr.Gate.Contracts.Receive.AttestSeed
import ProvableZdr.Gate.Contracts.CallSetup.Prefix
import ProvableZdr.Gate.Proof.ReceiveWeightsWord
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.Crypto.Word

/-! LOAD pointer-slot provenance (gate_phase block 46).

`lea r14,[rbx+0x3080]` at 0x401dd2 takes the received-body address; nine stack stores keep R14;
`mov [rsp+0xf8],r14` at 0x401e41 writes the pointer slot; twelve further stores (all outside
`[rsp+0xf8, rsp+0x100)`) and the six argument moves keep it; `lea rdi,[rsp+0xf8]` at 0x401ed1
points RDI at the slot and the five later moves keep RDI. Interleaved decisions keep both. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-! ### Generic path tools -/

/-- An accepted dispatcher path splits at any list boundary. -/
theorem dispatcher_path_split {s t} {xs ys : List Edge} (path : DispatcherPath s (xs ++ ys) t) :
    ∃ m, DispatcherPath s xs m ∧ DispatcherPath m ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil, path⟩
  | cons x xs ih =>
    cases path with
    | cons step allow rest =>
      obtain ⟨m,first,second⟩ := ih rest
      exact ⟨m, .cons step allow first, second⟩

theorem dispatcher_path_head {s t} {x : Edge} {ys : List Edge} (path : DispatcherPath s (x :: ys) t) :
    x.before = s := by
  cases path
  rfl

/-- Under a PID-1 singleton, an observation kept by each listed PID-1 instruction and by every
decision that leaves the process view alone is kept along the whole accepted path. -/
theorem solo_path_keeps {α : Type} {s t steps} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (archive : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (S : List (BitVec 64)) (pcs : ∀ e ∈ steps, ∀ ip, parentInstruction e = some ip → ip ∈ S)
    (f : KernelState → α)
    (frame : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP ∈ S → KernelTables s u ∧ f u = f s)
    (view : ∀ {s u}, SameProcessView s u → f u = f s) :
    f t = f s ∧ Solo pid1 t := by
  induction path with
  | nil => exact ⟨rfl, solo⟩
  | @cons s d u es tail t step _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨task,found,user⟩ := solo.user
    have active : Control.selected s := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
    have here : f u = f s ∧ Solo pid1 u := by
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i,rfl⟩ := run
        have ip : parentInstruction e = some s.RIP := by
          simp [parentInstruction,e,active.1,active.2]
        obtain ⟨h,m⟩ := archive e List.mem_cons_self
        have kept := frame m active step (pcs e List.mem_cons_self _ ip)
        exact ⟨kept.2, solo.of_tables kept.1⟩
      · obtain same | impossible := solo.interleaving (fun _ _ => False)
          (fun i eq => (run ⟨i,eq⟩).elim) step
        · exact ⟨view same, same.solo solo⟩
        · contradiction
    obtain ⟨rest,last⟩ := ih here.2 (fun a mem => archive a (List.mem_cons_of_mem _ mem))
      (fun a mem => pcs a (List.mem_cons_of_mem _ mem))
    exact ⟨rest.trans here.1, last⟩

theorem parent_run {e : Edge} {ip : BitVec 64} (ran : parentInstruction e = some ip) :
    (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ e.before.RIP = ip := by
  unfold parentInstruction at ran
  cases d : e.decision <;> simp only [d] at ran <;> try contradiction
  rename_i i
  split at ran
  · rename_i selected
    exact ⟨⟨i,rfl⟩, by simpa [Control.selected] using selected, Option.some.inj ran⟩
  · contradiction

/-- Each edge of a suffix of an invariant history starts from an archived machine. -/
theorem archive_suffix {h s w} (inv : Invariant installed h s w) {front back : List Edge}
    (split : h = front ++ back) : ∀ e ∈ back, ∃ hist, Control.MachineControl hist e.before := by
  intro e mem
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem mem
  have found : h[front.length + xs.length]? = some e := by simp [split]
  obtain ⟨_,arch⟩ := inv.prefix _ e found
  exact ⟨_,arch.endpoint.refined.machine⟩

/-- A PID-1 instruction edge outside the child window: its archived machine, singleton,
accepted step and the accepted path after it. -/
theorem parent_edge {h s w front back e} {p : BitVec 64} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) (ran : parentInstruction e = some p)
    (outside : ¬ ChildWindow p.toNat) :
    ∃ i hist, e.decision = .run i ∧ Control.MachineControl hist e.before ∧ Control.selected e.before ∧
      e.before.RIP = p ∧ Solo pid1 e.before ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      DispatcherPath e.after back s := by
  obtain ⟨⟨i,run⟩,selected,ip⟩ := parent_run ran
  have reach : Reached installed (front ++ e :: back) s := split ▸ inv.reached
  obtain ⟨step,path⟩ := last_segment reach
  obtain ⟨_,arch⟩ := inv.prefix front.length e (by simp [split])
  have solo := dispatcher_solo arch.endpoint selected (by rw [ip]; exact outside)
  rw [run] at step
  exact ⟨i,_,run,arch.endpoint.refined.machine,selected,ip,solo,step,path⟩

theorem register_view {s u : KernelState} (same : SameProcessView s u) (r : Syntax.Reg) :
    u.regValue r = s.regValue r := by
  rw [same.cpu]
  rfl

theorem byte_view {s u : KernelState} (same : SameProcessView s u) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  simp only [Control.gateByte,KernelData.task?,KernelData.space?,same.tasks,same.spaces,same.backing]

/-! ### Block 46 -/

def loadR1 : List (BitVec 64) :=
  [0x401dd9,0x401de1,0x401ded,0x401df9,0x401e05,0x401e11,0x401e1d,0x401e29,0x401e35]
def loadR2 : List (BitVec 64) :=
  [0x401e49,0x401e55,0x401e5d,0x401e69,0x401e75,0x401e81,0x401e8d,0x401e99,0x401ea5,0x401eb1,
   0x401ebd,0x401ec9]
def loadR3 : List (BitVec 64) := [0x401ed9,0x401ee1,0x401ee9,0x401eee,0x401ef4]

def loadPeerPCs : List (BitVec 64) := 0x401dd2 :: (loadR1 ++ 0x401e41 :: (loadR2 ++ 0x401ed1 :: loadR3))

/-- Block 46 from `lea r14` through the CALL position. -/
def loadPeerPath : InstructionPath := ⟨fun j => (loadPeerPCs ++ [0x401efb]).getD j 0, 29⟩

theorem load_peer_protected : ProtectedInterior loadPeerPath := by
  unfold ProtectedInterior
  decide +kernel

theorem load_peer_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming loadPeerPath :=
  NoExceptionalIncoming.of_transfers load_peer_protected (by decide +kernel) coverage

theorem load_peer_incoming_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) :
    ¬ ExceptionalIncoming h loadPeerPath :=
  transfers.noExceptional inv load_peer_protected (by decide +kernel)

/-- The nine stores between `lea r14` and the slot store. -/
private noncomputable def r14Rows : List GateEffectSite := [
    phase_effect 0x401dd9, [0xC6, 0x84, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x00], 8, 46, 467, Img.Fn.f_4011a0.b46, 2,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401dd9 (.sib 4 none 0 (.d32 0xc0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401dd9 (.sib 4 none 0 (.d32 0xc0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x401de1, [0x48, 0xC7, 0x84, 0x24, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 46, 468, Img.Fn.f_4011a0.b46, 3,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x401de1 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xb8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x401de1 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xb8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x401ded, [0x48, 0xC7, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 46, 469, Img.Fn.f_4011a0.b46, 4,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x401ded 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xb0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x401ded 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xb0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x401df9, [0x48, 0xC7, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 46, 470, Img.Fn.f_4011a0.b46, 5,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x401df9 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xa8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x401df9 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xa8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x401e05, [0x48, 0xC7, 0x84, 0x24, 0xA0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 46, 471, Img.Fn.f_4011a0.b46, 6,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x401e05 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xa0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x401e05 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xa0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x401e11, [0x48, 0xC7, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 46, 472, Img.Fn.f_4011a0.b46, 7,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x401e11 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x98)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x401e11 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x98)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x401e1d, [0x48, 0xC7, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 46, 473, Img.Fn.f_4011a0.b46, 8,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x401e1d 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x90)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x401e1d 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x90)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x401e29, [0x48, 0xC7, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 46, 474, Img.Fn.f_4011a0.b46, 9,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x401e29 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x88)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x401e29 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x88)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x401e35, [0x48, 0xC7, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 46, 475, Img.Fn.f_4011a0.b46, 10,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x401e35 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x80)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x401e35 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x80)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))]

private noncomputable def slotRow : GateEffectSite :=
    phase_effect 0x401e41, [0x4C, 0x89, 0xB4, 0x24, 0xF8, 0x00, 0x00, 0x00], 8, 46, 476, Img.Fn.f_4011a0.b46, 11,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x401e41 0x4c (by decide +kernel) 6 (.sib 4 none 0 (.d32 0xf8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x401e41 0x4c (by decide +kernel) 6 (.sib 4 none 0 (.d32 0xf8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

private theorem r14_rows_pcs : r14Rows.map GateEffectSite.pc = loadR1 := by decide +kernel

private theorem r14_rows_regs : ∀ row ∈ r14Rows, ∀ (t : KernelState) (n : BitVec 5),
    Component.reg n ∉ (row.effect t).components := by
  intro row mem t n
  simp only [r14Rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [GateEffectSite.ofModels, movM64Imm32Effect, movM8Imm8Effect]

/-- The twelve stores after the slot store, as fixed-RSP ranges. -/
private noncomputable def slotKeepers : List DispatcherStore :=
  [phase_store 0x401e49, 0x160, 8, 46, 477, Img.Fn.f_4011a0.b46,
   phase_store 0x401e55, 0x228, 1, 46, 478, Img.Fn.f_4011a0.b46,
   phase_store 0x401e5d, 0x220, 8, 46, 479, Img.Fn.f_4011a0.b46,
   phase_store 0x401e69, 0x218, 8, 46, 480, Img.Fn.f_4011a0.b46,
   phase_store 0x401e75, 0x210, 8, 46, 481, Img.Fn.f_4011a0.b46,
   phase_store 0x401e81, 0x208, 8, 46, 482, Img.Fn.f_4011a0.b46,
   phase_store 0x401e8d, 0x200, 8, 46, 483, Img.Fn.f_4011a0.b46,
   phase_store 0x401e99, 0x1f8, 8, 46, 484, Img.Fn.f_4011a0.b46,
   phase_store 0x401ea5, 0x1f0, 8, 46, 485, Img.Fn.f_4011a0.b46,
   phase_store 0x401eb1, 0x1e8, 8, 46, 486, Img.Fn.f_4011a0.b46,
   phase_store 0x401ebd, 0x1e0, 8, 46, 487, Img.Fn.f_4011a0.b46,
   phase_store 0x401ec9, 0x0, 8, 46, 488, Img.Fn.f_4011a0.b46]

private theorem slot_keepers_rows : ∀ row ∈ slotKeepers,
    row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc ∧
      (row.offset + row.width ≤ 0xf8 ∨ 0x100 ≤ row.offset) := by
  decide +kernel

private theorem slot_keepers_pcs : slotKeepers.map DispatcherStore.pc = loadR2.map BitVec.toNat := by
  decide +kernel

/-- `mov`/`lea` argument assignments before the CALL (rows of `p256RegisterMoves`). -/
def loadArgMoves : List RegisterMove :=
  [⟨0x401ed1,8,7,.stack 0xf8⟩, ⟨0x401ed9,8,2,.stack 0x160⟩, ⟨0x401ee1,8,1,.stack 0x1e0⟩,
   ⟨0x401ee9,5,6,.immediate 1⟩, ⟨0x401eee,6,8,.immediate 73⟩, ⟨0x401ef4,7,9,.immediate 0x301000⟩]

private theorem load_args_listed : ∀ row ∈ loadArgMoves, row ∈ abiRegisterMoves := by decide

private theorem load_args_pcs :
    (0x401ed1 :: loadR3).map BitVec.toNat = loadArgMoves.map RegisterMove.pc := by
  decide

private theorem load_args_dst : ∀ row ∈ loadArgMoves.tail, row.dst ≠ 7 := by decide

private theorem arg_move {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (site : s.RIP ∈ 0x401ed1 :: loadR3) :
    ∃ row ∈ loadArgMoves, s.RIP.toNat = row.pc ∧ u.external = s.external ∧
      u.GPR[gprIndex row.dst] = row.src.value s ∧
      ∀ n : BitVec 5, n ≠ row.dst → u.GPR[gprIndex n] = s.GPR[gprIndex n] := by
  have named := List.mem_map_of_mem (f := BitVec.toNat) site
  rw [load_args_pcs] at named
  obtain ⟨row,member,eq⟩ := List.mem_map.mp named
  obtain ⟨v,ran,_,dst,ext,others,_⟩ := register_step m active row (load_args_listed row member) eq.symm i
  obtain rfl := (Step.Result.next.inj (ran.symm.trans run)).1
  exact ⟨row,member,eq.symm,ext,dst,others⟩

/-- `lea r14,[rbx+0x3080]`. -/
private theorem lea_r14 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401dd2) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .r14 = s.regValue .rbx + 0x3080 := by
  obtain ⟨ref,found,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide +kernel) i
  have code : ∀ x ∈ codeRange 0x401dd2 [0x4c,0x8d,0xb3,0x80,0x30,0x00,0x00], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1dd2 7 <;> decide +kernel
  have fetched : CodeIn (codeRange 0x401dd2 [0x4c,0x8d,0xb3,0x80,0x30,0x00,0x00]) s :=
    fun x mem => m.code active x (code x mem)
  have source : CodeIn (codeRange s.RIP [0x4c,0x8d,0xb3,0x80,0x30,0x00,0x00]) s := pc ▸ fetched
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn source (by decide) (by decide)
  have free := refusal_of_codeAt s [0x4c,0x8d,0xb3,0x80,0x30,0x00,0x00] (by decide) bytes low
  obtain ⟨v,actual,_,holds,kernel⟩ := engineStep_of_stepExact s pid1 ref i found ready
    (StepEffectAt.of_model (lea_r64_effect_step 0x401dd2 0x4c (by decide) 6 (.base 3 (.d32 0x3080)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x401dd2 0x4c (by decide) 6 (.base 3 (.d32 0x3080)) (by decide) (by decide) (by decide)) _ _)
    fetched pc free
  obtain rfl := (Step.Result.next.inj (actual.symm.trans run)).1
  exact ⟨kernel, holds.writes⟩

private theorem r1_step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (site : s.RIP ∈ loadR1) :
    KernelTables s u ∧ u.regValue .r14 = s.regValue .r14 := by
  rw [←r14_rows_pcs] at site
  obtain ⟨row,member,eq⟩ := List.mem_map.mp site
  have result := row.step m active eq.symm run
  refine ⟨by unfold KernelTables; rw [result.2], ?_⟩
  exact result.1.agrees.agree (.reg 14) (r14_rows_regs row member _ 14) rfl

private theorem slot_store {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401e41) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ memLoad u.external (s.regValue .rsp + 0xf8) 64 = s.regValue .r14 := by
  have result := slotRow.step m active pc run
  refine ⟨by unfold KernelTables; rw [result.2], ?_⟩
  have word := result.1.writes
  change memLoad u.external (s.regValue .rsp + 0xf8) 64 = s.regValue .r14 at word
  exact word

private theorem slot_keeper {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (row : DispatcherStore) (site : s.RIP.toNat = row.pc)
    (listed : row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (apart : row.offset + row.width ≤ 0xf8 ∨ 0x100 ≤ row.offset)
    (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ ∀ j < 8, Control.gateByte u (0x447ac8+j) = Control.gateByte s (0x447ac8+j) := by
  have backing := dispatcher_local_backing m active (by rw [site]; exact listed) run
  refine ⟨by unfold KernelTables; rw [backing], fun j hj => gateByte_of_store_list m active backing ?_⟩
  intro x mem eq
  obtain ⟨a,n,inRange,k,hk,addr⟩ := pid1StoreRange_of_byte mem
  rw [row.range s i site, List.mem_singleton] at inRange
  cases inRange
  have sp : (s.regValue .rsp).toNat = 0x4479d0 :=
    m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl (by
      change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4
      rw [site]; exact row.body))
  have small := row.locals
  rw [addr] at eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, sp, Nat.reducePow] at eq
  omega

/-- After the slot store, every instruction of the block keeps the eight slot bytes. -/
private theorem r2_step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (site : s.RIP ∈ loadR2 ++ 0x401ed1 :: loadR3) :
    KernelTables s u ∧ ∀ j < 8, Control.gateByte u (0x447ac8+j) = Control.gateByte s (0x447ac8+j) := by
  rcases List.mem_append.mp site with store | move
  · have named := List.mem_map_of_mem (f := BitVec.toNat) store
    rw [←slot_keepers_pcs] at named
    obtain ⟨row,member,eq⟩ := List.mem_map.mp named
    obtain ⟨listed,apart⟩ := slot_keepers_rows row member
    exact slot_keeper m active row eq.symm listed apart run
  · obtain ⟨_,_,_,ext,_,_⟩ := arg_move m active run move
    exact ⟨by unfold KernelTables; rw [ext], fun _ _ => by simp only [Control.gateByte,ext]⟩

private theorem r3_step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (site : s.RIP ∈ loadR3) :
    KernelTables s u ∧ u.regValue .rdi = s.regValue .rdi := by
  obtain ⟨row,member,pc,ext,_,others⟩ := arg_move m active run (List.mem_cons_of_mem _ site)
  refine ⟨by unfold KernelTables; rw [ext], ?_⟩
  have tail : row ∈ loadArgMoves.tail := by
    rcases List.mem_cons.mp member with rfl | later
    · exfalso
      have named := List.mem_map_of_mem (f := BitVec.toNat) site
      rw [pc] at named
      revert named
      decide
    · exact later
  exact others 7 (fun eq => load_args_dst row tail eq.symm)

private theorem lea_rdi {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401ed1) (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.regValue .rdi = s.regValue .rsp + 0xf8 := by
  obtain ⟨row,member,atPC,ext,dst,_⟩ :=
    arg_move m active run (by rw [pc]; exact List.mem_cons_self)
  refine ⟨by unfold KernelTables; rw [ext], ?_⟩
  rw [pc] at atPC
  have first : row = ⟨0x401ed1,8,7,.stack 0xf8⟩ := by
    revert member atPC
    generalize row = r
    decide +revert
  subst first
  exact dst

/-- At the CALL to p256_public_key_from_sec1_bytes, RDI points at the slot and the slot holds the
value `lea r14,[rbx+0x3080]` computed at the start of block 46. -/
theorem load_peer_slot_on {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x401efb) (incoming : ¬ ExceptionalIncoming h loadPeerPath) :
    ∃ pre first tail, h = pre ++ first :: tail ∧ parentInstruction first = some 0x401dd2 ∧
      reg s .rdi = Control.phaseSP + 0xf8 ∧
      ∀ j < 8, Control.gateByte s (Control.phaseSP + 0xf8 + j) =
        some (storedByte (first.before.regValue .rbx + 0x3080) j) := by
  have away : ∀ j < loadPeerPath.steps, loadPeerPath.pc (j+1) ≠ 0x400000 := by decide +kernel
  have last : loadPeerPath.pc loadPeerPath.steps = 0x401efb := by decide +kernel
  have pos : parentAt s (loadPeerPath.pc loadPeerPath.steps) :=
    ⟨_,Control.activeContext active.1 active.2,by rw [last]; exact pc⟩
  obtain ⟨pre,suffix,split,seq⟩ := noExceptional_history incoming inv away (Nat.le_refl _) pos
  have measured : (List.range 29).map loadPeerPath.pc = loadPeerPCs := by decide +kernel
  change suffix.filterMap parentInstruction = (List.range 29).map loadPeerPath.pc at seq
  rw [measured] at seq
  unfold loadPeerPCs at seq
  obtain ⟨idle,a,La,rfl,_,aRan,seqA⟩ := List.filterMap_eq_cons_iff.mp seq
  obtain ⟨L1,Lb,rfl,seq1,seqB⟩ := List.filterMap_eq_append_iff.mp seqA
  obtain ⟨idle2,x,Lc,rfl,idle2seq,xRan,seqC⟩ := List.filterMap_eq_cons_iff.mp seqB
  obtain ⟨L2,Ld,rfl,seq2,seqD⟩ := List.filterMap_eq_append_iff.mp seqC
  obtain ⟨idle3,y,L3,rfl,idle3seq,yRan,seq3⟩ := List.filterMap_eq_cons_iff.mp seqD
  obtain ⟨z,L2',rfl⟩ : ∃ z L2', L2 = z :: L2' := by
    cases L2 with
    | nil => simp [loadR2] at seq2
    | cons z L2' => exact ⟨z,L2',rfl⟩
  -- The three PID-1 instruction edges that change the tracked values.
  have splitA : h = (pre ++ idle) ++ a :: ((L1 ++ idle2) ++ x :: (((z :: L2') ++ idle3) ++ y :: L3)) := by
    rw [split]; simp
  have splitX : h = (pre ++ idle ++ a :: (L1 ++ idle2)) ++ x :: (((z :: L2') ++ idle3) ++ y :: L3) := by
    rw [split]; simp
  have splitY : h = (pre ++ idle ++ a :: (L1 ++ idle2) ++ x :: ((z :: L2') ++ idle3)) ++ y :: L3 := by
    rw [split]; simp
  obtain ⟨ia,_,_,ma,sela,pcA,soloA,stepA,pathA⟩ := parent_edge inv splitA aRan (by decide)
  obtain ⟨ix,_,_,mx,selx,pcX,soloX,stepX,pathX⟩ := parent_edge inv splitX xRan (by decide)
  obtain ⟨iy,_,_,my,sely,pcY,soloY,stepY,pathY⟩ := parent_edge inv splitY yRan (by decide)
  -- R14 from `lea r14` to the slot store.
  have leaA := lea_r14 ma sela pcA stepA
  have tablesA : KernelTables a.before a.after := by unfold KernelTables; rw [leaA.1]
  obtain ⟨mid,seg1,toX⟩ := dispatcher_path_split pathA
  have midX : x.before = mid := dispatcher_path_head toX
  have archA := archive_suffix inv (front := pre ++ idle ++ [a])
    (back := (L1 ++ idle2) ++ x :: (((z :: L2') ++ idle3) ++ y :: L3)) (by rw [split]; simp)
  have r14 := solo_path_keeps seg1 (soloA.of_tables tablesA)
    (fun e mem => archA e (List.mem_append_left _ mem)) loadR1
    (by
      intro e mem ip ran
      rcases List.mem_append.mp mem with early | late
      · rw [←seq1]; exact List.mem_filterMap.mpr ⟨e,early,ran⟩
      · rw [idle2seq e late] at ran; contradiction)
    (fun s => s.regValue .r14) r1_step (fun same => register_view same _)
  -- The slot store and the eight bytes it writes.
  have stored := slot_store mx selx pcX stepX
  have spX : x.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (mx.dispatcher.stack _ (Control.activeContext selx.1 selx.2) (.inl (by
      change 0x4011b1 ≤ x.before.RIP.toNat ∧ x.before.RIP.toNat ≤ 0x4057e4
      rw [pcX]; decide)))
  have soloX' := soloX.of_tables stored.1
  have zx : z.before = x.after := dispatcher_path_head (t := s) (ys := L2' ++ idle3 ++ y :: L3)
    (by simpa using pathX)
  have archX := archive_suffix inv (front := pre ++ idle ++ a :: (L1 ++ idle2) ++ [x])
    (back := ((z :: L2') ++ idle3) ++ y :: L3) (by rw [split]; simp)
  obtain ⟨_,mz⟩ := archX z (by simp)
  rw [zx] at mz
  have selX' : Control.selected x.after := by
    obtain ⟨t,found,user⟩ := soloX'.user
    exact ⟨soloX'.current,by simp [found,user,Task.Phase.isUser]⟩
  have word := stored.2
  rw [spX, show (0x4479d0 : BitVec 64) + 0xf8 = 0x447ac8 by decide] at word
  have written : ∀ j < 8, Control.gateByte x.after (0x447ac8 + j) =
      some (storedByte (x.before.regValue .r14) j) := by
    intro j hj
    exact weights_bss_word_byte mz selX' 0x447ac8 _ word j (by omega)
      (by change 0x408000 ≤ 0x447ac8 + j; omega) (by change 0x447ac8 + j < 0x554728; omega)
  -- The slot bytes survive to the CALL.
  have slotKept : ∀ j < 8, Control.gateByte s (0x447ac8 + j) = Control.gateByte x.after (0x447ac8 + j) := by
    intro j hj
    refine (solo_path_keeps pathX soloX' archX
      (loadR2 ++ 0x401ed1 :: loadR3) ?_ (fun s => Control.gateByte s (0x447ac8 + j))
      (fun m sel run site => ⟨(r2_step m sel run site).1, (r2_step m sel run site).2 j hj⟩)
      (fun same => byte_view same _)).1
    intro e mem ip ran
    rcases List.mem_append.mp mem with early | late
    · rcases List.mem_append.mp early with stores | quiet
      · exact List.mem_append_left _ (by rw [←seq2]; exact List.mem_filterMap.mpr ⟨e,stores,ran⟩)
      · rw [idle3seq e quiet] at ran; contradiction
    · rcases List.mem_cons.mp late with rfl | rest
      · rw [yRan] at ran; cases ran; exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (by
          rw [←seq3]; exact List.mem_filterMap.mpr ⟨e,rest,ran⟩))
  -- RDI from `lea rdi` to the CALL.
  have leaY := lea_rdi my sely pcY stepY
  have spY : y.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (my.dispatcher.stack _ (Control.activeContext sely.1 sely.2) (.inl (by
      change 0x4011b1 ≤ y.before.RIP.toNat ∧ y.before.RIP.toNat ≤ 0x4057e4
      rw [pcY]; decide)))
  have archY := archive_suffix inv
    (front := pre ++ idle ++ a :: (L1 ++ idle2) ++ x :: ((z :: L2') ++ idle3) ++ [y])
    (back := L3) (by rw [split]; simp)
  have rdi := solo_path_keeps pathY (soloY.of_tables leaY.1) archY
    loadR3 (by intro e mem ip ran; rw [←seq3]; exact List.mem_filterMap.mpr ⟨e,mem,ran⟩)
    (fun s => s.regValue .rdi) r3_step (fun same => register_view same _)
  refine ⟨pre ++ idle,a,_,splitA,aRan,?_,?_⟩
  · unfold reg
    rw [rdi.1, leaY.2, spY]
    decide
  · intro j hj
    have chain : x.before.regValue .r14 = a.before.regValue .rbx + 0x3080 := by
      rw [midX]; exact r14.1.trans leaA.2
    rw [show Control.phaseSP + 0xf8 + j = 0x447ac8 + j by rfl, slotKept j hj, written j hj, chain]

end ProvableZdr.Gate.Proof.Receive
