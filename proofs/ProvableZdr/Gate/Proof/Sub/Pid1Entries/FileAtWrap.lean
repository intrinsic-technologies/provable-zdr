import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtFrame

/-! # The model file at the record point: a system-call wrapper under one call

A wrapper around one SYSCALL (`plain` instructions, the SYSCALL, a RET) that is called from one
PC. `Skel x h s` is the control invariant of such a wrapper: while its call is on top of the call
stack, PID 1's visible context is inside the wrapper and its saved entry is the wrapper's SYSCALL;
no frame below the top is that call.

`issue_ext` is the exact effect of a SYSCALL instruction (PID 1 is parked, nothing else changes),
and `ready_issue` carries the model file across it. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open CallSetup Census WriteCensus

/-! ### The call stack -/

theorem push_edge {e : Edge} {f : CallFrame} (pushed : stackChange e = .push f) :
    f.edge = e ∧ gateCallLength e.before.RIP.toNat = some f.length := by
  classical
  cases d : e.decision <;> simp only [stackChange, d] at pushed
  all_goals try contradiction
  split at pushed <;> try contradiction
  split at pushed <;> try contradiction
  split at pushed
  · rename_i len code
    cases pushed
    exact ⟨rfl, code⟩
  · split at pushed <;> contradiction

theorem caller_keep {h : List Edge} {e : Edge} (keep : stackChange e = .keep) (pc : Nat) :
    Caller (h ++ [e]) pc ↔ Caller h pc := by
  unfold Caller
  rw [callStack_snoc, keep]
  rfl

/-- A call from `pc` on top after an edge was on top before it, or the edge is the call. -/
theorem caller_snoc {h : List Edge} {e : Edge} {pc : Nat}
    (below : ∀ f ∈ (callStack h).tail, f.edge.before.RIP.toNat ≠ pc)
    (c : Caller (h ++ [e]) pc) :
    (stackChange e = .keep ∧ Caller h pc) ∨
      (∃ f, stackChange e = .push f ∧ e.before.RIP.toNat = pc) := by
  obtain ⟨f, head, call⟩ := c
  rw [callStack_snoc] at head
  cases change : stackChange e with
  | keep =>
    rw [change] at head
    exact .inl ⟨rfl, f, head, call⟩
  | push g =>
    rw [change] at head
    cases Option.some.inj head
    obtain ⟨edge, _⟩ := push_edge change
    exact .inr ⟨_, rfl, edge ▸ call⟩
  | pop =>
    rw [change] at head
    exact (below f (List.mem_of_head? head) call).elim
  | retire =>
    rw [change] at head
    cases head

theorem below_snoc {h : List Edge} {e : Edge} {pc : Nat}
    (below : ∀ f ∈ (callStack h).tail, f.edge.before.RIP.toNat ≠ pc)
    (fresh : ∀ f, stackChange e = .push f → ¬ Caller h pc) :
    ∀ f ∈ (callStack (h ++ [e])).tail, f.edge.before.RIP.toNat ≠ pc := by
  rw [callStack_snoc]
  cases change : stackChange e with
  | keep => exact below
  | push g =>
    intro f mem call
    change f ∈ callStack h at mem
    cases stack : callStack h with
    | nil => rw [stack] at mem; cases mem
    | cons top rest =>
      rw [stack] at mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact fresh g change ⟨f, by rw [stack]; rfl, call⟩
      · exact below f (by rw [stack]; exact old) call
  | pop =>
    intro f mem
    exact below f (List.mem_of_mem_tail mem)
  | retire =>
    intro f mem
    cases mem

theorem carries_syscall {entry saved : SyscallEntry}
    (carries : Coverage.Carries (.syscall saved) entry) : entry = saved := by
  rcases carries with eq | ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq <;> rfl

/-! ### Arrivals at the continuation of one call -/

/-- CALL rows whose continuation is among `tgts` are at `call`. -/
def contOk (call : Nat) (tgts : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord (.callPush n) _ => !tgts.contains (p.1.toNat + n) || p.1.toNat == call
  | _ => true

/-- A selected PID-1 instruction that lands, selected, on one of `tgts` starts at one of `srcs`,
or it returns under the call at `call`. -/
theorem into_call (srcs tgts : List Nat) (call : Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : All.allEntries.all (contOk call tgts) = true)
    (reached : ∀ n ∈ tgts, ReleasePC.reached n = true)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨ Caller h call := by
  rcases into_gen_src srcs tgts sweep reached inv src active step selU target with
    from_ | ⟨f, tail, head, top⟩
  · exact .inl from_
  · have live : f ∈ callStack h := head ▸ List.mem_cons_self
    obtain ⟨rowOk, _⟩ := Sub.Pid1Stack.frame_callTop inv live
    obtain ⟨_, _, _, _, _, len⟩ := callStack_origin live
    obtain ⟨_, hiPC⟩ := LiveCryptoDF.reached_bounds (Sub.Pid1Stack.reached_of_call len)
    have value := Sub.Pid1Stack.cont_toNat rowOk hiPC
    obtain ⟨np', rowMem⟩ := Sub.Pid1Stack.frame_row inv live
    have ok := List.all_eq_true.mp calls _ rowMem
    have landed : tgts.contains (f.edge.before.RIP.toNat + f.length) = true := by
      apply List.contains_iff_mem.mpr
      have eq : u.RIP.toNat = f.edge.before.RIP.toNat + f.length := by
        rw [top]; exact value
      rw [← eq]; exact target
    have ok' : (!tgts.contains (f.edge.before.RIP.toNat + f.length) ||
        f.edge.before.RIP.toNat == call) = true := ok
    rw [landed] at ok'
    exact .inr ⟨f, by rw [head]; rfl, eq_of_beq ok'⟩

/-! ### Stores that miss an interval -/

/-- Kinds of store that cannot reach `[lo, hi)`, whatever the registers hold. -/
def kindMisses (lo hi : Nat) : WriteKind → Bool
  | .none => true
  | .const base w =>
    decide (base.toNat + w ≤ 2 ^ 64) && (decide (base.toNat + w ≤ lo) || decide (hi ≤ base.toNat))
  | _ => false

theorem kind_misses {lo hi : Nat} {wk : WriteKind} (ok : kindMisses lo hi wk = true)
    {s : KernelState} {a : Nat} (inLo : lo ≤ a) (inHi : a < hi) : ¬ wk.MayWrite s a := by
  cases wk with
  | none => exact id
  | const base w =>
    simp only [kindMisses, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    rintro ⟨j, small, rfl⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at inLo inHi
    have := base.isLt
    omega
  | push => simp [kindMisses] at ok
  | call _ => simp [kindMisses] at ok
  | regDisp _ _ _ => simp [kindMisses] at ok
  | regIdx _ _ _ _ _ => simp [kindMisses] at ok
  | rep _ => simp [kindMisses] at ok

/-- A CALL's slot under the main frame's stack pointer misses the session scalars. -/
theorem call_misses {s : KernelState} (rsp : s.regValue .rsp = 0x44bfa0) {len : Nat} {a : Nat}
    (inLo : 0x5510d8 ≤ a) : ¬ (WriteKind.call len).MayWrite s a := by
  rintro ⟨j, small, rfl⟩
  have push : pushAddr s = 0x44bf98 := by
    show stackPtr s - 8 = _
    rw [show stackPtr s = s.regValue .rsp from rfl, rsp]
    decide
  rw [push] at inLo
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at inLo
  have lit : (0x44bf98 : BitVec 64).toNat = 0x44bf98 := by decide
  omega

/-! ### The bytes form of the carried fact -/

/-- `Kept` across a change that keeps the index, the descriptor, the state and the file. -/
theorem kept_of_bytes {s u : KernelState}
    (bytes : ∀ a, 0x5510d8 ≤ a → a < 0x5510e1 → Control.gateByte u a = Control.gateByte s a)
    (files : ∀ off, Receive.ModelFileReady s off → Receive.ModelFileReady u off)
    (kept : Kept s) : Kept u := by
  intro state
  rw [bytes 0x5510e0 (by decide) (by decide)] at state
  obtain ⟨j, small, index, ready⟩ := kept state
  refine ⟨j, small, ?_, files _ ready⟩
  apply Receive.bytesAt_of_gateByte_eq index (by rw [Receive.littleBytes4_size]; decide)
  intro k lt
  rw [Receive.littleBytes4_size] at lt
  exact bytes _ (by omega) (by omega)

theorem kept_idle {h : List Edge} {e : Edge} (idle : Idle h e) (kept : Kept e.before) :
    Kept e.after :=
  kept_of_bytes (fun a _ _ => idle.bytes a) idle.files kept

/-! ### The SYSCALL instruction -/

set_option maxRecDepth 32768 in
private theorem syscall_keeps :
    syscallPCs.all (fun pc => gateKeepsFrames pc.toNat) = true := by
  decide +kernel

/-- A SYSCALL instruction keeps the call stack. -/
theorem issue_keep {s u : KernelState} {i : StepInputs} {es : List Event}
    (site : s.RIP ∈ syscallPCs) : stackChange ⟨s, .run i, u, es⟩ = .keep :=
  stackChange_of_keepPC (List.all_eq_true.mp syscall_keeps _ site)

/-- A SYSCALL instruction parks PID 1 with a saved entry and changes nothing else. -/
theorem issue_ext {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : s.RIP ∈ syscallPCs) (run : Engine.step P s (.run i) = .next u es) :
    ∃ task phase, s.external.task? pid1 = some task ∧
      u.external = s.external.setTask pid1 { task with phase := phase } := by
  let check (n : Nat) := let off := n - 0x400000
    decide (chunkedRead Img.textSection.bytes off 2 = [0x0f, 0x05] ∧
      off + 2 ≤ Img.textSection.bytes.size ∧
      Img.textSection.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧
      0x400000 ≤ n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString)
  have checked : (syscallPCs.map BitVec.toNat).all check = true := by decide +kernel
  have ⟨bytes, bounds, base, lo, hi, single⟩ := of_decide_eq_true
    (show decide _ = true from List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨_, site, rfl⟩))
  have text := Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ 2 bytes (by decide) bounds (by simpa using base)
  obtain ⟨ref, _, _⟩ := m.user active
  obtain ⟨encoded, bound⟩ := codeAt_of_codeIn (m.fetch active text) (by decide) (by decide)
  have setup := m.syscall active
  have hlookup : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have user : ref.task.phase = .user := by
    have isUser := ref.user
    change ref.task.phase.isUser = true at isUser
    cases hp : ref.task.phase <;> simp [hp, Task.Phase.isUser] at isUser ⊢
  have ran := Syscall.engineStep_syscall s pid1 ref.task i active.1 hlookup user ref.spacePresent
    ((m.gateAt active lo hi).ready single i) setup.lstar setup.sce encoded bound
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  exact ⟨ref.task, _, hlookup, rfl⟩

/-- The model file across a SYSCALL instruction. -/
theorem ready_issue {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : s.RIP ∈ syscallPCs) (run : Engine.step P s (.run i) = .next u es)
    (bytes : ∀ a, Control.gateByte u a = Control.gateByte s a) {off : Nat}
    (ready : Receive.ModelFileReady s off) : Receive.ModelFileReady u off := by
  obtain ⟨task, phase, found, ext⟩ := issue_ext m active site run
  obtain ⟨r⟩ := ready
  have fs : u.external.fileSystem = s.external.fileSystem := by rw [ext]; rfl
  have sp : u.external.spaces = s.external.spaces := by rw [ext]; rfl
  have bk : u.external.backing = s.external.backing := by rw [ext]; rfl
  have lookup : descriptorFile? u pid1 r.fd = some r.opened := by
    have same : descriptorFile? u pid1 r.fd = descriptorFile? s pid1 r.fd := by
      unfold descriptorFile?
      rw [ext, task?_setTask, found]
      rfl
    exact same.trans r.lookup
  have vm := r.vm
  have storage := r.storage
  exact ⟨⟨r.fd, r.opened, r.md, r.sz, r.ps, r.fdSmall,
    Receive.bytesAt_of_gateByte_eq r.fdBytes (by rw [Receive.littleBytes4_size]; decide)
      (fun j _ => bytes _),
    lookup, r.target, r.writable, r.offset, by rw [fs]; exact r.meta7,
    ⟨by rw [fs]; exact vm.contents, by rw [bk]; exact vm.layout,
     by intro q hq; rw [bk]; exact vm.canonical q hq,
     by intro f' hne n ps' hget j p' hpi; rw [bk]; exact vm.other f' hne n ps' (fs ▸ hget) hpi,
     by intro sid sp' hsp a p' hbp; rw [bk]
        exact vm.mapped sid sp' (by simpa [KernelData.space?, sp] using hsp) a p' hbp,
     by simpa [VM.NoFileMappings, KernelData.space?, sp] using vm.unmapped⟩,
    ⟨by rw [bk]; exact storage.cursor,
     by intro sz' ps' hget; exact storage.contents sz' ps' (fs ▸ hget)⟩⟩⟩

/-! ### A wrapper and its checks -/

/-- A wrapper around one SYSCALL, called from one PC: the PC of the CALL, the wrapper's
instructions before the SYSCALL, and the SYSCALL. The RET follows the SYSCALL. -/
structure Wrapper where
  call : Nat
  plain : List Nat
  sys : Nat

/-- The PCs of the wrapper. -/
def Wrapper.pcs (x : Wrapper) : List Nat := x.plain ++ [x.sys, x.sys + 2]

/-- The rows of the CALL, the SYSCALL and the RET. -/
def Wrapper.rowOk (x : Wrapper) (p : BitVec 64 × StepKind) : Bool :=
  (p.1.toNat != x.call ||
    match p.2 with
    | .ord (.callPush _) (.callDirect t) => x.pcs.contains t.toNat
    | _ => false) &&
  (p.1.toNat != x.sys || match p.2 with | .sys => true | _ => false) &&
  (p.1.toNat != x.sys + 2 || match p.2 with | .ord .retPop .ret => true | _ => false)

/-- The checks on the census. -/
structure Wrapper.Ok (x : Wrapper) : Prop where
  plain : All.allEntries.all (plainOk x.plain [x.sys]) = true
  rows : All.allEntries.all x.rowOk = true
  reached : (x.call :: x.pcs).all ReleasePC.reached = true
  noCall : x.pcs.all (fun n => (gateCallLength n).isNone) = true
  only : syscallPCs.all (fun pc => !x.pcs.contains pc.toNat || pc.toNat == x.sys) = true
  bound : x.sys + 2 < 2 ^ 64

theorem Wrapper.sys_mem (x : Wrapper) : x.sys ∈ x.pcs := by simp [Wrapper.pcs]

theorem Wrapper.ret_mem (x : Wrapper) : x.sys + 2 ∈ x.pcs := by simp [Wrapper.pcs]

section Rows
variable {x : Wrapper} (ok : x.Ok)
include ok

theorem Wrapper.Ok.reach {n : Nat} (mem : n ∈ x.call :: x.pcs) : ReleasePC.reached n = true :=
  List.all_eq_true.mp ok.reached n mem

/-- An instruction of the wrapper before its SYSCALL. -/
theorem Wrapper.Ok.plain_run {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (inside : s.RIP.toNat ∈ x.plain) :
    Pid1Phase.RunRow s u ∧ stackChange ⟨s, .run i, u, es⟩ = .keep ∧ u.RIP.toNat ∈ x.pcs := by
  obtain ⟨row, keep, next⟩ := FileAt.plain_run x.plain [x.sys] ok.plain
    (fun n mem => ok.reach (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
    inv active step inside
  refine ⟨row, keep, ?_⟩
  rcases next with stay | out
  · exact List.mem_append_left _ stay
  · rw [List.mem_singleton.mp out]
    exact x.sys_mem

/-- The wrapper's SYSCALL. -/
theorem Wrapper.Ok.sys_run {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (at_ : s.RIP.toNat = x.sys) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Pid1Phase.Issued s entry := by
  obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached
    (ok.reach (at_ ▸ List.mem_cons_of_mem _ x.sys_mem))
  have hok := List.all_eq_true.mp ok.rows (s.RIP, kind) hmem
  have hspec := hspecFn inv active rfl step
  unfold Wrapper.rowOk at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  rcases (Bool.or_eq_true _ _).mp hok.1.2 with ne | isSys
  · exact ((bne_iff_ne.mp ne) at_).elim
  · cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, issued, _⟩ := hspec
      exact ⟨task, entry, found, phase, issued⟩
    | ord _ _ => cases isSys

/-- The wrapper's RET. -/
theorem Wrapper.Ok.ret_run {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (at_ : s.RIP.toNat = x.sys + 2) :
    Pid1Phase.RunRow s u ∧ stackChange ⟨s, .run i, u, es⟩ = .pop ∧
      Pid1Phase.RetSuccessor s ∧ u.RIP = stackTop s := by
  obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached
    (ok.reach (at_ ▸ List.mem_cons_of_mem _ x.ret_mem))
  have hok := List.all_eq_true.mp ok.rows (s.RIP, kind) hmem
  have hspec := hspecFn inv active rfl step
  unfold Wrapper.rowOk at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  rcases (Bool.or_eq_true _ _).mp hok.2 with ne | isRet
  · exact ((bne_iff_ne.mp ne) at_).elim
  · cases kind with
    | sys => cases isRet
    | ord se np =>
      cases se <;> cases np <;> first
        | exact ⟨hspec.1, hspec.2.1.2, hspec.2.2.1, hspec.2.2.2⟩
        | cases isRet

/-- The wrapper's CALL. -/
theorem Wrapper.Ok.call_run {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (at_ : s.RIP.toNat = x.call) :
    Pid1Phase.RunRow s u ∧ (∃ len, stackChange ⟨s, .run i, u, es⟩ =
      .push ⟨⟨s, .run i, u, es⟩, len⟩) ∧ u.RIP.toNat ∈ x.pcs := by
  obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached
    (ok.reach (by rw [at_]; exact List.mem_cons_self))
  have hok := List.all_eq_true.mp ok.rows (s.RIP, kind) hmem
  have hspec := hspecFn inv active rfl step
  unfold Wrapper.rowOk at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  rcases (Bool.or_eq_true _ _).mp hok.1.1 with ne | isCall
  · exact ((bne_iff_ne.mp ne) at_).elim
  · cases kind with
    | sys => cases isCall
    | ord se np =>
      cases se <;> cases np <;> first
        | exact ⟨hspec.1, ⟨_, hspec.2.1.2⟩, by
            rw [hspec.2.2.1]; exact List.contains_iff_mem.mp isCall⟩
        | cases isCall

end Rows

/-! ### The control invariant -/

/-- Control facts of a wrapper called from one PC. -/
structure Skel (x : Wrapper) (h : List Edge) (s : KernelState) : Prop where
  /-- Under the call, PID 1's visible context is inside the wrapper. -/
  inside : Caller h x.call → ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ x.pcs
  /-- The call does not lie below the top frame. -/
  below : ∀ f ∈ (callStack h).tail, f.edge.before.RIP.toNat ≠ x.call
  /-- Under the call, PID 1's saved entry is the wrapper's SYSCALL. -/
  saved : Caller h x.call → ∀ task entry, s.external.task? pid1 = some task →
    Coverage.Carries task.phase entry → entry.returnPoint.rip.toNat = x.sys + 2

theorem Skel.run {x : Wrapper} (ok : x.Ok) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (skel : Skel x h s) : Skel x (h ++ [⟨s, .run i, u, es⟩]) u := by
  have here := selected_visible active
  have fresh : ∀ f, stackChange ⟨s, .run i, u, es⟩ = .push f → ¬ Caller h x.call := by
    intro f push c
    have inW : s.RIP.toNat ∈ x.pcs := skel.inside c _ here
    obtain ⟨_, len⟩ := push_edge push
    have none := List.all_eq_true.mp ok.noCall _ inW
    change gateCallLength s.RIP.toNat = some f.length at len
    rw [len] at none
    cases none
  have under : Caller (h ++ [⟨s, .run i, u, es⟩]) x.call →
      (stackChange ⟨s, .run i, u, es⟩ = .keep ∧ Caller h x.call ∧ s.RIP.toNat ∈ x.pcs) ∨
      (∃ f, stackChange ⟨s, .run i, u, es⟩ = .push f ∧ s.RIP.toNat = x.call) := by
    intro c
    rcases caller_snoc skel.below c with ⟨keep, old⟩ | ⟨f, push, pc⟩
    · exact .inl ⟨keep, old, skel.inside old _ here⟩
    · exact .inr ⟨f, push, pc⟩
  refine ⟨?_, below_snoc skel.below fresh, ?_⟩
  · intro c ctx vis
    rcases under c with ⟨keep, _, inW⟩ | ⟨f, push, pc⟩
    · rcases List.mem_append.mp inW with plain | rest
      · obtain ⟨row, _, next⟩ := ok.plain_run inv active step plain
        cases visible_selected (selected_of_row row active) vis
        exact next
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
        rcases rest with pc | pc
        · obtain ⟨task, entry, found, phase, _⟩ := ok.sys_run inv active step pc
          rw [hidden_of_carries found (.inl phase)] at vis
          cases vis
        · obtain ⟨_, pop, _⟩ := ok.ret_run inv active step pc
          rw [pop] at keep
          cases keep
    · obtain ⟨row, _, next⟩ := ok.call_run inv active step pc
      cases visible_selected (selected_of_row row active) vis
      exact next
  · intro c task entry found carries
    rcases pid1_run_row_or_syscall inv active step with
      row | ⟨saved, issuedEntry, lookup, phase, issued⟩
    · exact (Sub.Pid1Stack.noCarries_of_selected (selected_of_row row active) found
        carries).elim
    · cases Option.some.inj (lookup.symm.trans found)
      rw [phase] at carries
      cases carries_syscall carries
      have keep : stackChange ⟨s, .run i, u, es⟩ = .keep := issue_keep issued.site
      have inW : s.RIP.toNat ∈ x.pcs := skel.inside ((caller_keep keep _).mp c) _ here
      have pc : s.RIP.toNat = x.sys := by
        rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp ok.only _ issued.site) with
          out | eq
        · rw [List.contains_iff_mem.mpr inW] at out
          cases out
        · exact eq_of_beq eq
      rw [issued.ret]
      show (s.RIP + 2).toNat = x.sys + 2
      rw [BitVec.toNat_add, pc]
      exact Nat.mod_eq_of_lt ok.bound

theorem Skel.other {x : Wrapper} {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s) (skel : Skel x h s) :
    Skel x (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step notOwn
  have callers := caller_keep (h := h) keep x.call
  refine ⟨?_, ?_, ?_⟩
  · intro c ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact skel.inside (callers.mp c) ctx old
    · change (entry.complete v).RIP.toNat ∈ x.pcs
      rw [syscallComplete_rip, skel.saved (callers.mp c) task entry found carries]
      exact x.ret_mem
  · rw [callStack_snoc, keep]
    exact skel.below
  · intro c task entry found carries
    obtain ⟨old, was, held⟩ := frame.carries task entry found carries
    exact skel.saved (callers.mp c) old entry was held

/-- The control invariant at every reached state with source facts. -/
theorem skel {x : Wrapper} (ok : x.Ok) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : Skel x h s := by
  have none : ∀ pc, ¬ Caller [] pc := by
    rintro pc ⟨f, head, _⟩
    simp [callStack] at head
  refine srcAlong (A := Skel x) ?_ ?_ inv src
  · intro b s _ _
    exact ⟨fun c => (none _ c).elim, by simp [callStack], fun c => (none _ c).elim⟩
  · intro h s w d u es v invS srcS _ _ step ih
    have held : Skel x h s := ih invS srcS (Nat.le_refl _)
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, active⟩ := own
      exact Skel.run ok invS active step held
    · exact Skel.other invS srcS step (fun i eq sel => own ⟨i, eq, sel⟩) held

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
