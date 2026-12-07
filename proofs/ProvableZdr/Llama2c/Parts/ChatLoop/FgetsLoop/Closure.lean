import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides
import ProvableZdr.Llama2c.Main.Exit.Targets
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Malloc
import ProvableZdr.Llama2c.Certificates.ChatCode.RegisterExt

namespace ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Musl.Stdio
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Parts.Chat Parts.Chat.NativePrompt
open Img

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-! ### 1. 14-function transitive closure of `fgets` -/

def fgetsClosureNames : List Sym := [
  "__errno_location", "__lockfile", "__stdio_read", "__stdio_write", "__stdout_write",
  "__syscall_ret", "__toread", "__uflow", "__unlockfile",
  "fgets", "memchr", "memcpy", "sn_write", "string_read"
]

def fgetsCount : Sym → Nat
  | "__errno_location" => 1 | "__lockfile" => 15 | "__stdio_read" => 15
  | "__stdio_write" => 17 | "__stdout_write" => 7 | "__syscall_ret" => 4
  | "__toread" => 6 | "__uflow" => 7 | "__unlockfile" => 8
  | "fgets" => 37 | "memchr" => 24 | "memcpy" => 8
  | "sn_write" => 8 | "string_read" => 6
  | _ => 0

theorem fgetsCount_pos_iff (f : Sym) : 0 < fgetsCount f ↔ f ∈ fgetsClosureNames := by
  unfold fgetsCount; split <;> simp_all [fgetsClosureNames]

private theorem fgetsCount_ne_printfCore {f : Sym} (h : 0 < fgetsCount f) : f ≠ "printf_core" := by
  have hall : fgetsClosureNames.all (fun g => decide (g ≠ "printf_core")) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall f ((fgetsCount_pos_iff f).mp h))

theorem fgetsCount_ne_main {f : Sym} (h : 0 < fgetsCount f) : f ≠ "main" := by
  have hall : fgetsClosureNames.all (fun g => decide (g ≠ "main")) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall f ((fgetsCount_pos_iff f).mp h))

theorem fgetsCount_chatAllocMember {f : Sym} (h : 0 < fgetsCount f) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f := by
  have hall : fgetsClosureNames.all (fun g => decide (g ∈ Certificates.ChatCode.Closure.chatNames)) = true := by
    decide +kernel
  exact .inl (of_decide_eq_true (List.all_eq_true.mp hall f ((fgetsCount_pos_iff f).mp h)))

theorem fgetsCount_chatReach {f : Sym} (h : 0 < fgetsCount f) (b : Nat) :
    Certificates.ChatCode.ReachExt.chatReach f b := by
  rw [Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore (fgetsCount_ne_printfCore h)]
  trivial

private def fgetsOffsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 k))

private theorem fgetsOffsetsChecked :
    entries.all (fun e => fgetsCount e.fn.name == 0 || fgetsOffsetsOK e) = true := by
  decide +kernel

private theorem fgetsAddresses {f e} (member : 0 < fgetsCount f) (found : image.entry f = some e) (i) :
    MallocReach.ordinaryPC (e.place.pc e.fn.code i) = true := by
  obtain ⟨registered, name⟩ := Image.ofList_entry_eq_some found
  have ok := List.all_eq_true.mp fgetsOffsetsChecked _ registered
  simp only [Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok with zero | yes
  · exfalso; rw [name] at zero; omega
  · exact List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))

private theorem fgetsBlocksOfChecked {f : Sym} {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, fgetsCount f ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin (fgetsCount f),
      (e₀.func.blocks i.val).any (Llama2c.Main.Exit.Targets.targets fgetsCount f) = true) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, e.func.blocks b = some body →
        Llama2c.Main.Exit.Targets.targets fgetsCount f body = true := by
  intro e found b body hb
  cases Option.some.inj (found.symm.trans lookup)
  have hlt : b < fgetsCount f := by
    apply Nat.lt_of_not_ge
    intro hge; rw [past b hge] at hb; contradiction
  simpa only [hb, Option.any_some] using checked ⟨b, hlt⟩

local macro "check_fgets_sym" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact fgetsBlocksOfChecked
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place)
    (by decide +kernel))

private theorem fgetsBlocks_closed :
    ∀ {f e}, 0 < fgetsCount f → image.entry f = some e →
      ∀ b body, e.func.blocks b = some body →
        Llama2c.Main.Exit.Targets.targets fgetsCount f body = true := by
  intro f e hpos
  have hmem := (fgetsCount_pos_iff f).mp hpos
  simp only [fgetsClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_fgets_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · check_fgets_sym "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past
  · check_fgets_sym "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.blocks_past
  · check_fgets_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past
  · check_fgets_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past
  · check_fgets_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
  · check_fgets_sym "__toread" Fn.__toread.fn place___toread Fn.__toread.blocks_past
  · check_fgets_sym "__uflow" Fn.__uflow.fn place___uflow Fn.__uflow.blocks_past
  · check_fgets_sym "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past
  · check_fgets_sym "fgets" Fn.fgets.fn place_fgets Fn.fgets.blocks_past
  · check_fgets_sym "memchr" Fn.memchr.fn place_memchr Fn.memchr.blocks_past
  · check_fgets_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
  · check_fgets_sym "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past
  · check_fgets_sym "string_read" Fn.string_read.fn place_string_read Fn.string_read.blocks_past

/-! ### 2. File-byte preservation (`BodyKeeps`) for all 14 functions -/

section FgetsWriteForms
open WriteForms WriteCheck

private theorem opKeepsCallMem {p am rs} :
    OpKeeps (.exec p (ForAllInputs (DataCallMemPre p am))
      (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) rs) := by
  intro args m v k ev start files
  rw [exec_callMem_kernel_ptr] at ev
  split at ev <;> cases ev
  rename_i h; exact files.store h.1.1

local elab "check_cm_write" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainTarget
  let op := goal.getAppArgs.back!
  if op.isAppOf ``OpOn.exec then
    let args := op.getAppArgs
    if (args[args.size - 3]!.find? (·.isConstOf ``DataCallMemPre)).isSome then
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact opKeepsCallMem))
      return
  Lean.Elab.Tactic.evalTactic (← `(tactic| check_file_write))

local macro "check_cm_body" body:ident : tactic => `(tactic|
  (unfold $body
   simp only [cutBlock, Llama2c.Main.BuildTokenizerSampler.BodyKeeps, and_true]
   repeat' apply And.intro
   all_goals first | exact True.intro | check_cm_write))

local elab "certify_cm_blocks " symbol:ident count:num " as " result:ident : command => do
  let name := symbol.getId
  let path := `ProvableZdr.Llama2c.Img.Fn ++ name
  let ir := Lean.mkIdent (path ++ `ir)
  let place := Lean.mkIdent (`ProvableZdr.Llama2c.Img ++ Lean.Name.mkSimple ("place_" ++ name.toString))
  let theoremName := fun (i : Nat) => Lean.mkIdent <| result.getId.appendAfter ("_b" ++ toString i)
  for i in [:count.getNat] do
    let b := Lean.mkIdent (path ++ Lean.Name.mkSimple ("b" ++ toString i))
    let h := theoremName i
    Lean.Elab.Command.elabCommand (← `(private theorem $h (π : Placement) : Llama2c.Main.BuildTokenizerSampler.BodyKeeps ($b π) := by check_cm_body $b))
  let rec tree (fuel index stride : Nat) : Lean.Elab.Command.CommandElabM Lean.Term := do
    if index ≥ count.getNat then return ← `(tableNil)
    match fuel with
    | 0 => throwError "inconsistent block count"
    | n+1 =>
      let h := theoremName index
      let left ← tree n (index+stride) (2*stride)
      let right ← tree n (index+2*stride) (2*stride)
      `(tableNode _ _ _ ($h $place) $left $right)
  let proof ← tree (count.getNat+1) 0 1
  Lean.Elab.Command.elabCommand (← `(private theorem $result : ∀ b body, ($ir $place).blocks b = some body → Llama2c.Main.BuildTokenizerSampler.BodyKeeps body :=
    $proof))

certify_file_blocks __lockfile 15 as wfLockfile
certify_file_blocks __stdio_read 15 as wfStdioRead
certify_file_blocks __stdio_write 17 as wfStdioWrite
certify_file_blocks __stdout_write 7 as wfStdoutWrite
certify_cm_blocks __toread 6 as wfToread
certify_cm_blocks __uflow 7 as wfUflow
certify_file_blocks __unlockfile 8 as wfUnlockfile
certify_file_blocks fgets 37 as wfFgets
certify_file_blocks memchr 24 as wfMemchr
certify_file_blocks sn_write 8 as wfSnWrite
certify_file_blocks string_read 6 as wfStringRead

theorem fgetsWrites {f e} (member : 0 < fgetsCount f) (lookup : image.entry f = some e) :
    ∀ b body, e.func.blocks b = some body → BodyKeeps body := by
  have hmem := (fgetsCount_pos_iff f).mp member
  simp only [fgetsClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · registered_write lookup "__errno_location" Fn.__errno_location.fn place___errno_location errno
  · registered_write lookup "__lockfile" Fn.__lockfile.fn place___lockfile wfLockfile
  · registered_write lookup "__stdio_read" Fn.__stdio_read.fn place___stdio_read wfStdioRead
  · registered_write lookup "__stdio_write" Fn.__stdio_write.fn place___stdio_write wfStdioWrite
  · registered_write lookup "__stdout_write" Fn.__stdout_write.fn place___stdout_write wfStdoutWrite
  · registered_write lookup "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret syscallRet
  · registered_write lookup "__toread" Fn.__toread.fn place___toread wfToread
  · registered_write lookup "__uflow" Fn.__uflow.fn place___uflow wfUflow
  · registered_write lookup "__unlockfile" Fn.__unlockfile.fn place___unlockfile wfUnlockfile
  · registered_write lookup "fgets" Fn.fgets.fn place_fgets wfFgets
  · registered_write lookup "memchr" Fn.memchr.fn place_memchr wfMemchr
  · registered_write lookup "memcpy" Fn.memcpy.fn place_memcpy memcpy
  · registered_write lookup "sn_write" Fn.sn_write.fn place_sn_write wfSnWrite
  · registered_write lookup "string_read" Fn.string_read.fn place_string_read wfStringRead

end FgetsWriteForms

/-! ### 3. Pure-path transport along any `StepsN` or `ExecWithin` in the `fgets` closure -/

theorem chatStack_readFrames (site : Guide.Site) :
    ChatStack (Guide.readFrames site mainCaller) := by
  refine ⟨[.call "chat" site.readBack (some ⟨64, site.readPC⟩)], rfl, ?_⟩
  intro fr hfr
  obtain rfl := List.mem_singleton.mp hfr
  exact ⟨"chat", site.readBack, some ⟨64, site.readPC⟩, rfl, .inl (by decide), trivial⟩

private structure FgetsCursor (t : Thread KernelData) : Prop where
  member : 0 < fgetsCount t.fn
  frames : ∀ fr ∈ t.stack, ∃ g k pc, fr = .call g k pc ∧ 0 < fgetsCount g
  targets : Llama2c.Main.Exit.Targets.targets fgetsCount t.fn t.cursor.body = true
  keeps : BodyKeeps t.cursor.body
  apart : Basic.Space.FilesApart t.cursor.store

private theorem FgetsCursor.atBlock {f b args k st t}
    (en : Thread.enter image f b args k st = some t)
    (member : 0 < fgetsCount f)
    (frames : ∀ fr ∈ st, ∃ g k pc, fr = .call g k pc ∧ 0 < fgetsCount g)
    (apart : Basic.Space.FilesApart t.cursor.store) : FgetsCursor t := by
  obtain ⟨F, body, found, block, rfl⟩ := Thread.enter_eq_some en
  obtain ⟨e, he, rfl⟩ := Image.func_eq_some found
  exact ⟨member, frames, fgetsBlocks_closed member he b body block, fgetsWrites member he b body block, apart⟩

private theorem FgetsCursor.atFn {f args k st t}
    (en : Thread.enterFn image f args k st = some t)
    (member : 0 < fgetsCount f)
    (frames : ∀ fr ∈ st, ∃ g k pc, fr = .call g k pc ∧ 0 < fgetsCount g)
    (apart : Basic.Space.FilesApart t.cursor.store) : FgetsCursor t := by
  obtain ⟨F, body, found, block, rfl⟩ := Thread.enterFn_eq_some en
  obtain ⟨e, he, rfl⟩ := Image.func_eq_some found
  exact ⟨member, frames, fgetsBlocks_closed member he e.func.entry body block,
    fgetsWrites member he e.func.entry body block, apart⟩

private theorem FgetsCursor.afterTransfer {f b frames u}
    (member : 0 < fgetsCount f)
    (hFrames : ∀ fr ∈ frames, ∃ g k pc, fr = .call g k pc ∧ 0 < fgetsCount g)
    (tr : Transfer Value KernelData Target Target.sig Reg.count)
    (safe : Llama2c.Main.Exit.Targets.allowed fgetsCount tr)
    (go : Thread.transfer image f b frames tr = .next u)
    (apart : Basic.Space.FilesApart u.cursor.store) : FgetsCursor u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases frames with
    | nil => contradiction
    | cons fr rest =>
      obtain ⟨g, k, pc, rfl, gmem⟩ := hFrames fr List.mem_cons_self
      simp only [Thread.transfer_returned, Thread.ret_call] at go
      split at go
      · exact FgetsCursor.atBlock (Thread.Outcome.ofOption_eq_next.mp go) gmem
          (fun fr' h' => hFrames fr' (List.mem_cons_of_mem _ h')) apart
      · contradiction
  | jump loc =>
    obtain ⟨target, args, k⟩ := loc
    cases target with
    | «local» _ => exact FgetsCursor.atBlock (Thread.Outcome.ofOption_eq_next.mp go) member hFrames apart
    | fn _ => exact FgetsCursor.atFn (Thread.Outcome.ofOption_eq_next.mp go) safe hFrames apart
    | dyn | sigreturn | sys | trap => exact False.elim safe
  | call loc ret =>
    obtain ⟨target, args, k⟩ := loc
    rcases ret with @⟨_, dest, kept, arity, pc⟩
    cases dest with
    | «local» r =>
      have nextFrames : ∀ fr ∈ Frame.call f r pc :: frames, ∃ g k pc', fr = .call g k pc' ∧ 0 < fgetsCount g :=
        fun fr hfr => (List.mem_cons.mp hfr).elim (fun e => e ▸ ⟨f, r, pc, rfl, member⟩) (hFrames fr)
      cases target with
      | «local» _ => exact FgetsCursor.atBlock (Thread.Outcome.ofOption_eq_next.mp go) member nextFrames apart
      | fn _ => exact FgetsCursor.atFn (Thread.Outcome.ofOption_eq_next.mp go) safe nextFrames apart
      | dyn | sigreturn => exact False.elim safe
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

private theorem FgetsCursor.step {t u} (h : FgetsCursor t) (go : t.step image = .next u) :
    FgetsCursor u := by
  have files : Files t.cursor.store u.cursor.store :=
    h.keeps.next ⟨h.apart, rfl, fun _ _ _ _ => rfl⟩ go
  obtain ⟨F, found⟩ := Thread.step_func go (by simp)
  by_cases inside : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inside] at go
    split at go
    · rename_i c adv
      cases go
      exact ⟨h.member, h.frames, Llama2c.Main.Exit.Targets.advance h.targets adv,
        (h.keeps.advance adv ⟨h.apart, rfl, fun _ _ _ _ => rfl⟩).1, files.1⟩
    · contradiction
  · rw [Thread.step_last found inside] at go
    exact FgetsCursor.afterTransfer h.member h.frames _
      (Llama2c.Main.Exit.Targets.evalAllowed _ h.targets _ _) go files.1

private theorem FgetsCursor.stepsN {n t u} (h : FgetsCursor t) (steps : StepsN image n t u) :
    FgetsCursor u := by
  induction steps with
  | zero => exact h
  | succ go _ ih => exact ih (h.step go)

private theorem stepsN_deterministic {n a u v}
    (h1 : StepsN image n a u) (h2 : StepsN image n a v) : u = v := by
  induction h1 generalizing v with
  | zero => cases h2; rfl
  | succ s1 _ ih =>
    cases h2 with
    | succ s2 t2 => cases Thread.Outcome.next.inj (s1.symm.trans s2); exact ih t2

private theorem stepsN_split {n a b} (steps : StepsN image n a b) {i : Nat} (hi : i < n) :
    ∃ u v, StepsN image i a u ∧ u.step image = .next v := by
  induction steps generalizing i with
  | zero => omega
  | @succ m t mid last go tail ih =>
    cases i with
    | zero => exact ⟨t, mid, .zero _, go⟩
    | succ j => obtain ⟨u, v, pref, step⟩ := ih (i := j) (by omega); exact ⟨u, v, .succ go pref, step⟩

private theorem chatStack_append_closure {st extra : List (Frame KernelData)}
    (hSt : ChatStack st) (hEx : ∀ fr ∈ extra, ∃ g k pc, fr = .call g k pc ∧ 0 < fgetsCount g) :
    ChatStack (extra ++ st) := by
  obtain ⟨frames, rfl, hFrames⟩ := hSt
  refine ⟨extra ++ frames, (List.append_assoc extra frames mainCaller).symm, ?_⟩
  intro fr hfr
  rcases List.mem_append.mp hfr with h1 | h2
  · obtain ⟨g, k, pc, rfl, gmem⟩ := hEx fr h1
    exact ⟨g, k, pc, rfl, fgetsCount_chatAllocMember gmem, fgetsCount_chatReach gmem k⟩
  · exact hFrames fr h2

private theorem FgetsCursor.pureStepFacts {l : Launch} {u v' : Thread KernelData} {st : List (Frame KernelData)}
    (h : FgetsCursor u) (hSt : ChatStack st)
    (go : (u.withStack (u.stack ++ st)).step image = .next v') :
    let u' := u.withStack (u.stack ++ st)
    Certificates.ChatCode.RegisteredExt.chatAllocMember u'.fn ∧ Certificates.ChatCode.ReachExt.chatReach u'.fn u'.label ∧
    ChatStack u'.stack ∧ u'.fn ≠ "main" ∧
    (∀ {base s}, ThreadAt Img.instrs base u' s → MallocReach.ordinaryPC s.RIP = true) ∧
    Ladder.FileSystemUnchanged {l.initial with external := u'.cursor.store} {l.initial with external := v'.cursor.store} := by
  refine ⟨fgetsCount_chatAllocMember h.member, fgetsCount_chatReach h.member u.label,
    chatStack_append_closure hSt h.frames, fgetsCount_ne_main h.member, ?_, ?_⟩
  · intro base s hat
    obtain ⟨e, found, pc⟩ := hat.rip
    rw [pc]
    exact fgetsAddresses h.member found _
  · exact (h.keeps.next (t := u.withStack (u.stack ++ st)) ⟨h.apart, rfl, fun _ _ _ _ => rfl⟩ go).2

theorem fgetsPurePath {l : Launch} {n blk v m a b} {st : List (Frame KernelData)}
    (hEnter : Thread.enter image "fgets" blk v m [] = some a)
    (hApart : Basic.Space.FilesApart a.cursor.store) (hSt : ChatStack st)
    (steps : StepsN image n a b) :
    PurePath l (a.withStack st) n := by
  have hStack : a.stack = [] := by obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some hEnter; rfl
  have hStart := FgetsCursor.atBlock hEnter (by decide : 0 < fgetsCount "fgets") (by simp) hApart
  intro i u' v' hi pref go
  obtain ⟨u, _, s1, _⟩ := stepsN_split steps hi
  have s1' : StepsN image i (a.withStack st) (u.withStack (u.stack ++ st)) := by
    have h := s1.append st; rwa [hStack, List.nil_append] at h
  have hEqU := stepsN_deterministic pref s1'
  subst hEqU
  exact (hStart.stepsN s1).pureStepFacts hSt go

theorem fgetsExecPurePath {l : Launch} {B blk v m a out retTarget} {st : List (Frame KernelData)}
    (hEnter : Thread.enter image "fgets" blk v m [] = some a)
    (hApart : Basic.Space.FilesApart a.cursor.store) (hSt : ChatStack st)
    (exec : ExecWithin image B a out)
    (pop : Thread.ret image st out = .next retTarget) :
    ∃ k, StepsN image (k + 1) (a.withStack st) retTarget ∧ PurePath l (a.withStack st) (k + 1) := by
  have hStack : a.stack = [] := by obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some hEnter; rfl
  obtain ⟨k, u, _, steps, done⟩ := exec
  obtain ⟨uEmpty, uRet⟩ := step_done_withStack done st
  have hStart := FgetsCursor.atBlock hEnter (by decide : 0 < fgetsCount "fgets") (by simp) hApart
  have stepsLifted : StepsN image k (a.withStack st) (u.withStack st) := by
    have h := steps.append st; rwa [hStack, List.nil_append, uEmpty, List.nil_append] at h
  refine ⟨k, stepsLifted.trans (.succ (uRet.trans pop) (.zero _)), ?_⟩
  intro i u' v' hi pref go
  by_cases hlt : i < k
  · exact fgetsPurePath hEnter hApart hSt steps hlt pref go
  · have heq : i = k := by omega
    subst heq
    have hEqU := stepsN_deterministic pref stepsLifted
    subst hEqU
    have hEqStack : u.withStack (u.stack ++ st) = u.withStack st := by rw [uEmpty, List.nil_append]
    rw [← hEqStack] at go ⊢
    exact (hStart.stepsN steps).pureStepFacts hSt go

end ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop
