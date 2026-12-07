import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkDef
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SiteCaller
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Chain
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.JointHistory

/-! # The read-section walk: control

The control facts of the walk, none of which mentions the monitor:

* `Skel h s`, a forward invariant of the call stack and of the read site:
  under a read call (`0x400b79`, `0x400ceb`) PID 1 is inside the read wrapper and its saved entry
  is the wrapper's SYSCALL; while `siteAt h s = .readFrame`, PID 1's visible PC is one of
  `regionPCs`, it is inside the wrapper only under a read call, and it has a saved entry only
  under a read call.
* `siteReadCaller_of`: the last clause, as the statement `SiteReadCaller`.
* `into_walk`: a selected instruction that lands on a PC of `walkPCs` starts at one of
  `sourcePCs`.
* `failSources_of`: a selected instruction that lands on the fail entry `0x40105c` starts at one
  of eight PCs.

The sweeps over `Census.All.allEntries` are `decide +kernel` checks on `Nat` lists. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

/-! ### PC lists -/

/-- The PCs whose step the walk proves: the record point, the read section and arm heads (all of
`walkPCs` but the four arm entries) and the wrapper. -/
def sourcePCs : List Nat :=
  0x400b5d :: (walkPCs.filter fun n =>
    n != 0x400fb8 && n != 0x400da8 && n != 0x400e89 && n != 0x400d32) ++ wrapperPCs

/-- The read section's unconditional jumps to the failure exit. -/
def exitJumps : List Nat :=
  [0x400bec, 0x400c16, 0x400c29, 0x400c3c, 0x400c67, 0x400c76, 0x400c85, 0x400c94, 0x400ca0]

/-- The rest of the read site: the failure exit and its return point in `_start`, and the panic
path of the length bound at `0x400cc4`. -/
def tailPCs : List Nat :=
  [0x4009a6, 0x4009aa, 0x4009ab, 0x4009ad, 0x4009af, 0x4009b1, 0x4009b3, 0x4009b4, 0x40000f,
   0x401174, 0x401179, 0x40117b, 0x40117e, 0x405e40, 0x405e41, 0x405e44, 0x405e30, 0x405e31,
   0x405e34, 0x4003f0, 0x4003f1]

/-- Every PC PID 1 visits while the site is `readFrame`. -/
def regionPCs : List Nat := sourcePCs ++ exitJumps ++ tailPCs

/-- The site entries the read site is left through. -/
def exitSites : List Nat := [0x400fb8, 0x400da8, 0x400d32, 0x400e89, 0x40105c, 0x400083]

/-! ### Sweeps over the census -/

def switchAll (j : GateJumpTable) (ok : Nat → Bool) : Bool :=
  (List.range j.count).all fun k => ok (rodataTarget (j.offset + 8 * k)).toNat

/-- A row that is not one of `srcs` has no successor among `tgts` (RET rows aside). -/
def intoOk (srcs tgts : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  if srcs.contains pc then true
  else
    match p.2 with
    | .sys => true
    | .ord _ np =>
      match np with
      | .fall nxt => !tgts.contains nxt.toNat
      | .branch tgt none => !tgts.contains tgt.toNat
      | .branch tgt (some fl) => !tgts.contains tgt.toNat && !tgts.contains fl.toNat
      | .callDirect tgt => !tgts.contains tgt.toNat
      | .callIndirect tgt => !tgts.contains tgt.toNat
      | .rep fl => !tgts.contains pc && !tgts.contains fl.toNat
      | .switch j => switchAll j fun t => !tgts.contains t
      | .ret => true

/-- A CALL row whose continuation is one of `tgts` is one of the two read calls. -/
def callOk (tgts : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord (.callPush n) _ =>
      !tgts.contains (p.1.toNat + n) || p.1.toNat == 0x400b79 || p.1.toNat == 0x400ceb
  | _ => true

set_option maxRecDepth 32768 in
private theorem allEntries_intoWalk : All.allEntries.all (intoOk sourcePCs walkPCs) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem allEntries_callWalk : All.allEntries.all (callOk walkPCs) = true := by
  decide +kernel

/-- A successor of a region row: inside the region or a site entry, and inside the wrapper
exactly when the row is. -/
private def succOk (pc nxt : Nat) : Bool :=
  (regionPCs.contains nxt || exitSites.contains nxt) &&
    (wrapperPCs.contains nxt == wrapperPCs.contains pc)

/-- The target of a region CALL: inside the region or a site entry, the CALL itself outside the
wrapper, and the target inside the wrapper exactly for the two read calls. -/
private def callSuccOk (pc tgt : Nat) : Bool :=
  (regionPCs.contains tgt || exitSites.contains tgt) && !wrapperPCs.contains pc &&
    (wrapperPCs.contains tgt == (pc == 0x400b79 || pc == 0x400ceb))

private def keeps : StackEffect → Bool
  | .keep | .add _ | .setConst _ | .fromR12 => true
  | _ => false

private def pushes : StackEffect → Bool
  | .callPush _ => true
  | _ => false

/-- The rows of the region: the only SYSCALL is the wrapper's, the only RETs are the wrapper's and
`gate_main`'s, the only CALLs into the wrapper are the two read calls, and every other successor
stays in the region or enters another site. -/
private def regionOk (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  if regionPCs.contains pc then
    match p.2 with
    | .sys => pc == 0x4000ce
    | .ord se np =>
      match np with
      | .fall nxt => keeps se && succOk pc nxt.toNat
      | .branch tgt none => keeps se && succOk pc tgt.toNat
      | .branch tgt (some fl) => keeps se && succOk pc tgt.toNat && succOk pc fl.toNat
      | .callDirect tgt => pushes se && callSuccOk pc tgt.toNat
      | .callIndirect _ => false
      | .rep _ => false
      | .switch j => keeps se && !wrapperPCs.contains pc && switchAll j fun t => succOk pc t
      | .ret => se == .retPop && (pc == 0x4000d0 || pc == 0x4009b4)
  else true

set_option maxRecDepth 32768 in
private theorem allEntries_regionOk : All.allEntries.all regionOk = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem lists_checked :
    (regionPCs.all fun n => ReleasePC.reached n) = true ∧
    (walkPCs.all fun n => ReleasePC.reached n && decide (n < 0x4011a0)) = true ∧
    (wrapperPCs.all fun n => sourcePCs.contains n) = true ∧
    (sourcePCs.all fun n => regionPCs.contains n) = true ∧
    (syscallPCs.all fun pc => gateKeepsFrames pc.toNat &&
      (!wrapperPCs.contains pc.toNat || pc == 0x4000ce)) = true ∧
    gateCallLength 0x400b79 = some 5 ∧ gateCallLength 0x400ceb = some 5 := by
  decide +kernel

theorem region_reached {n : Nat} (mem : n ∈ regionPCs) : ReleasePC.reached n = true :=
  List.all_eq_true.mp lists_checked.1 n mem

theorem walk_reached {n : Nat} (mem : n ∈ walkPCs) : ReleasePC.reached n = true ∧ n < 0x4011a0 := by
  have ok := List.all_eq_true.mp lists_checked.2.1 n mem
  simpa using ok

theorem wrapper_source {n : Nat} (mem : n ∈ wrapperPCs) : n ∈ sourcePCs :=
  List.contains_iff_mem.mp (List.all_eq_true.mp lists_checked.2.2.1 n mem)

theorem source_region {n : Nat} (mem : n ∈ sourcePCs) : n ∈ regionPCs :=
  List.contains_iff_mem.mp (List.all_eq_true.mp lists_checked.2.2.2.1 n mem)

theorem wrapper_region {n : Nat} (mem : n ∈ wrapperPCs) : n ∈ regionPCs :=
  source_region (wrapper_source mem)

private theorem syscall_row {pc : BitVec 64} (site : pc ∈ syscallPCs) :
    gateKeepsFrames pc.toNat = true ∧ (pc.toNat ∈ wrapperPCs → pc = 0x4000ce) := by
  have ok := List.all_eq_true.mp lists_checked.2.2.2.2.1 pc site
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  refine ⟨ok.1, fun mem => ok.2.resolve_left fun out => ?_⟩
  rw [List.contains_iff_mem.mpr mem] at out
  cases out

/-! ### Sites -/

theorem siteAt_snoc (h : List Edge) (e : Edge) (u : KernelState) :
    siteAt (h ++ [e]) u = (enterSite u).getD (siteAt h e.before) := by
  simp [siteAt, List.foldl_append]

theorem selected_of_enterSite {u : KernelState} {x : Site} (entered : enterSite u = some x) :
    Control.selected u := by
  by_cases cur : u.external.current = some pid1
  · by_cases usr : (u.external.task? pid1).any (fun t => t.phase.isUser) = true
    · exact ⟨cur, usr⟩
    · simp [enterSite, cur, usr] at entered
  · simp [enterSite, cur] at entered

theorem rip_of_enterSite_readFrame {u : KernelState} (entered : enterSite u = some .readFrame) :
    u.RIP.toNat = 0x400b5d := by
  unfold enterSite at entered
  split at entered
  · cases entered
  · split at entered
    · cases entered
    · split at entered <;> first | assumption | cases entered | (split at entered <;> cases entered)

theorem enterSite_exit {u : KernelState} (sel : Control.selected u)
    (pc : u.RIP.toNat ∈ exitSites) : ∃ x, enterSite u = some x ∧ x ≠ .readFrame := by
  have guard : (u.external.current != some pid1 ||
      !(u.external.task? pid1).any (fun t => t.phase.isUser)) = false := by
    simp [sel.1, sel.2]
  simp only [exitSites, List.mem_cons, List.not_mem_nil, or_false] at pc
  unfold enterSite
  rw [guard]
  rcases pc with pc | pc | pc | pc | pc | pc <;> rw [pc]
  · exact ⟨.load, rfl, by decide⟩
  · exact ⟨.weights, rfl, by decide⟩
  · exact ⟨.attest, rfl, by decide⟩
  · refine ⟨if u.regValue .r12 == 6 then .finish else .request, rfl, ?_⟩
    split <;> decide
  · exact ⟨.fail, rfl, by decide⟩
  · exact ⟨.cleanup, rfl, by decide⟩

/-- A new edge keeps the site `readFrame` only if the target enters it at the record point or the
site was already `readFrame`. -/
theorem site_snoc {h : List Edge} {e : Edge} {u : KernelState}
    (site : siteAt (h ++ [e]) u = .readFrame) :
    (Control.selected u ∧ u.RIP.toNat = 0x400b5d) ∨
      (enterSite u = none ∧ siteAt h e.before = .readFrame) := by
  rw [siteAt_snoc] at site
  cases entered : enterSite u with
  | none => rw [entered] at site; exact .inr ⟨rfl, site⟩
  | some x =>
    rw [entered] at site
    cases (show x = .readFrame from site)
    exact .inl ⟨selected_of_enterSite entered, rip_of_enterSite_readFrame entered⟩

/-! ### Contexts -/

theorem visible_selected {u : KernelState} {ctx : Ctx} (sel : Control.selected u)
    (vis : Control.scrubContext u = some ctx) : ctx = Machine.ThreadContext.capture u :=
  (Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans vis)).symm

theorem selected_of_row {s u : KernelState} (row : Pid1Phase.RunRow s u)
    (sel : Control.selected s) : Control.selected u :=
  ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩

theorem hidden_of_carries {s : KernelState} {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    Control.scrubContext s = none := by
  rcases carries with p | ⟨wait, p⟩ | ⟨code, p⟩ <;>
    simp [Control.scrubContext, found, p, bind, Option.bind]

theorem carries_syscall {entry saved : SyscallEntry}
    (carries : Coverage.Carries (.syscall saved) entry) : entry = saved := by
  rcases carries with p | ⟨wait, p⟩ | ⟨code, p⟩ <;> cases p
  rfl

/-! ### The call stack -/

/-- The frame is one of the two wire read calls. -/
def readCall (f : CallFrame) : Prop :=
  f.edge.before.RIP.toNat = ReleasePC.headerRead ∨ f.edge.before.RIP.toNat = ReleasePC.bodyRead

/-- A wire read call is on top of the call stack. -/
def ReadCaller (h : List Edge) : Prop :=
  Caller h ReleasePC.headerRead ∨ Caller h ReleasePC.bodyRead

theorem readCaller_iff {h : List Edge} :
    ReadCaller h ↔ ∃ f, (callStack h).head? = some f ∧ readCall f := by
  constructor
  · rintro (⟨f, head, pc⟩ | ⟨f, head, pc⟩)
    · exact ⟨f, head, .inl pc⟩
    · exact ⟨f, head, .inr pc⟩
  · rintro ⟨f, head, pc | pc⟩
    · exact .inl ⟨f, head, pc⟩
    · exact .inr ⟨f, head, pc⟩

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

theorem readCaller_keep {h : List Edge} {e : Edge} (keep : stackChange e = .keep) :
    ReadCaller (h ++ [e]) ↔ ReadCaller h := by
  unfold ReadCaller
  rw [caller_keep keep, caller_keep keep]

/-- A read call on top after an edge was on top before it, or the edge is the call. -/
theorem readCaller_snoc {h : List Edge} {e : Edge}
    (below : ∀ f ∈ (callStack h).tail, ¬ readCall f) (rc : ReadCaller (h ++ [e])) :
    (stackChange e = .keep ∧ ReadCaller h) ∨ (∃ f, stackChange e = .push f ∧ readCall f) := by
  obtain ⟨f, head, call⟩ := readCaller_iff.mp rc
  rw [callStack_snoc] at head
  cases change : stackChange e with
  | keep =>
    rw [change] at head
    exact .inl ⟨rfl, readCaller_iff.mpr ⟨f, head, call⟩⟩
  | push g =>
    rw [change] at head
    cases Option.some.inj head
    exact .inr ⟨_, rfl, call⟩
  | pop =>
    rw [change] at head
    exact (below f (List.mem_of_head? head) call).elim
  | retire =>
    rw [change] at head
    cases head

theorem below_snoc {h : List Edge} {e : Edge}
    (below : ∀ f ∈ (callStack h).tail, ¬ readCall f)
    (fresh : ∀ f, stackChange e = .push f → ¬ ReadCaller h) :
    ∀ f ∈ (callStack (h ++ [e])).tail, ¬ readCall f := by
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
      · exact fresh g change (readCaller_iff.mpr ⟨f, by rw [stack]; rfl, call⟩)
      · exact below f (by rw [stack]; exact old) call
  | pop =>
    intro f mem
    exact below f (List.mem_of_mem_tail mem)
  | retire =>
    intro f mem
    cases mem

/-! ### Main-proof facts in the form used here -/

theorem Premises.switch (p : Premises) : SwitchBounds :=
  switchBounds_of_coverage p.coverage Receive.pid1VisibleKept_closed p.machine

theorem Premises.onlyStart (p : Premises) : Receive.Pid1OnlyStartEntersMain :=
  pid1OnlyStartEntersMain_of_coverage p.coverage Receive.pid1VisibleKept_closed p.machine

/-- The word a gate RET pops is the continuation of the top frame. -/
theorem ret_top (p : Premises) {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (ret : Pid1Phase.RetSuccessor s) :
    ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation := by
  obtain ⟨lo, hi, opcode⟩ := ret
  obtain ⟨f, tail, head, slot⟩ := p.retAligned inv active lo hi opcode
  have saved := p.liveFrames inv f (by rw [head]; exact List.mem_cons_self)
  exact ⟨f, tail, head, saved.stackTop_eq active slot⟩

/-- The continuation of a live read call. -/
theorem readCall_continuation {h : List Edge} {f : CallFrame} (live : f ∈ callStack h)
    (call : readCall f) :
    (f.edge.before.RIP.toNat = ReleasePC.headerRead ∧ f.continuation = 0x400b7e) ∨
      (f.edge.before.RIP.toNat = ReleasePC.bodyRead ∧ f.continuation = 0x400cf0) := by
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin live
  rcases call with pc | pc
  · left
    rw [pc, lists_checked.2.2.2.2.2.1] at len
    have rip : f.edge.before.RIP = 0x400b79 := BitVec.toNat_inj.mp pc
    refine ⟨pc, ?_⟩
    unfold CallFrame.continuation
    rw [rip, ← Option.some.inj len]
    rfl
  · right
    rw [pc, lists_checked.2.2.2.2.2.2] at len
    have rip : f.edge.before.RIP = 0x400ceb := BitVec.toNat_inj.mp pc
    refine ⟨pc, ?_⟩
    unfold CallFrame.continuation
    rw [rip, ← Option.some.inj len]
    rfl

/-! ### One selected instruction of the region -/

/-- What a selected PID-1 instruction at a region PC does to the task, the call stack and the
PC. -/
inductive RegionRun (s u : KernelState) (e : Edge) : Prop
  | sys (task : Task) (entry : SyscallEntry) (pc : s.RIP = 0x4000ce)
      (found : u.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
      (issued : Pid1Phase.Issued s entry) (keep : stackChange e = .keep)
  | plain (row : Pid1Phase.RunRow s u) (keep : stackChange e = .keep)
      (next : u.RIP.toNat ∈ regionPCs ∨ u.RIP.toNat ∈ exitSites)
      (wrapper : u.RIP.toNat ∈ wrapperPCs ↔ s.RIP.toNat ∈ wrapperPCs)
  | call (row : Pid1Phase.RunRow s u) (len : Nat) (push : stackChange e = .push ⟨e, len⟩)
      (next : u.RIP.toNat ∈ regionPCs ∨ u.RIP.toNat ∈ exitSites)
      (outside : s.RIP.toNat ∉ wrapperPCs)
      (wrapper : u.RIP.toNat ∈ wrapperPCs ↔
        (s.RIP.toNat = ReleasePC.headerRead ∨ s.RIP.toNat = ReleasePC.bodyRead))
  | ret (row : Pid1Phase.RunRow s u) (pop : stackChange e = .pop) (top : u.RIP = stackTop s)
      (site : Pid1Phase.RetSuccessor s) (pc : s.RIP = 0x4000d0 ∨ s.RIP = 0x4009b4)

private theorem succOk_spec {pc nxt : Nat} (ok : succOk pc nxt = true) :
    (nxt ∈ regionPCs ∨ nxt ∈ exitSites) ∧ (nxt ∈ wrapperPCs ↔ pc ∈ wrapperPCs) := by
  simp only [succOk, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at ok
  refine ⟨ok.1, ?_⟩
  have same := ok.2
  constructor
  · intro mem
    rw [List.contains_iff_mem.mpr mem] at same
    exact List.contains_iff_mem.mp same.symm
  · intro mem
    rw [List.contains_iff_mem.mpr mem] at same
    exact List.contains_iff_mem.mp same

private theorem callSuccOk_spec {pc tgt : Nat} (ok : callSuccOk pc tgt = true) :
    (tgt ∈ regionPCs ∨ tgt ∈ exitSites) ∧ pc ∉ wrapperPCs ∧
      (tgt ∈ wrapperPCs ↔ (pc = 0x400b79 ∨ pc = 0x400ceb)) := by
  unfold callSuccOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨next, outside⟩, same⟩ := ok
  have same' := beq_iff_eq.mp same
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases (Bool.or_eq_true _ _).mp next with a | a
    · exact .inl (List.contains_iff_mem.mp a)
    · exact .inr (List.contains_iff_mem.mp a)
  · intro mem
    rw [List.contains_iff_mem.mpr mem] at outside
    cases outside
  · intro mem
    rw [List.contains_iff_mem.mpr mem] at same'
    rcases (Bool.or_eq_true _ _).mp same'.symm with a | a
    · exact .inl (beq_iff_eq.mp a)
    · exact .inr (beq_iff_eq.mp a)
  · intro pcs
    apply List.contains_iff_mem.mp
    rw [same']
    rcases pcs with a | a <;> simp [a]

private theorem keeps_spec {se : StackEffect} {s u : KernelState} {i es}
    (ok : keeps se = true) (holds : se.Holds s u i es) :
    stackChange ⟨s, .run i, u, es⟩ = .keep := by
  cases se <;> first | exact holds.2 | cases ok

theorem region_run_of {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (switch : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (inside : s.RIP.toNat ∈ regionPCs) : RegionRun s u ⟨s, .run i, u, es⟩ := by
  obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (region_reached inside)
  have hok := List.all_eq_true.mp allEntries_regionOk (s.RIP, kind) hmem
  have hspec := hspecFn inv active rfl step
  dsimp only [regionOk] at hok
  rw [List.contains_iff_mem.mpr inside] at hok
  simp only [↓reduceIte] at hok
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, issued, _, _⟩ := hspec
    have pc : s.RIP = 0x4000ce := BitVec.toNat_inj.mp (beq_iff_eq.mp hok)
    exact .sys task entry pc found phase issued
      (stackChange_of_keepPC (syscall_row issued.site).1)
  | ord se np =>
    obtain ⟨row, hse, hnp⟩ := hspec
    cases np with
    | fall nxt =>
      simp only [Bool.and_eq_true] at hok
      obtain ⟨next, wrapper⟩ := succOk_spec hok.2
      rw [← hnp.1] at next wrapper
      exact .plain row (keeps_spec hok.1 hse) next wrapper
    | branch tgt fallOpt =>
      cases fallOpt with
      | none =>
        simp only [Bool.and_eq_true] at hok
        obtain ⟨next, wrapper⟩ := succOk_spec hok.2
        rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
        · rw [← ht] at next wrapper
          exact .plain row (keeps_spec hok.1 hse) next wrapper
        · cases hbad
      | some fl =>
        simp only [Bool.and_eq_true] at hok
        rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
        · obtain ⟨next, wrapper⟩ := succOk_spec hok.1.2
          rw [← ht] at next wrapper
          exact .plain row (keeps_spec hok.1.1 hse) next wrapper
        · cases Option.some.inj hf
          obtain ⟨next, wrapper⟩ := succOk_spec hok.2
          rw [← hrip] at next wrapper
          exact .plain row (keeps_spec hok.1.1 hse) next wrapper
    | callDirect tgt =>
      rw [Bool.and_eq_true] at hok
      obtain ⟨hpush, hcall⟩ := hok
      obtain ⟨next, outside, wrapper⟩ := callSuccOk_spec hcall
      cases se with
      | callPush len =>
        rw [← hnp.1] at next wrapper
        exact .call row len hse.2 next outside wrapper
      | keep | add _ | setConst _ | retireConst _ | fromR12 | retPop => cases hpush
    | callIndirect tgt => cases hok
    | rep fl => cases hok
    | switch j =>
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hkeep, _⟩, hall⟩ := hok
      obtain ⟨hrip, hbound⟩ := hnp
      have hlt := switch j hrip
      have htarget := (hbound hlt).1
      have one := List.all_eq_true.mp hall (j.index s).toNat (List.mem_range.mpr hlt)
      obtain ⟨next, wrapper⟩ := succOk_spec one
      rw [← htarget] at next wrapper
      exact .plain row (keeps_spec hkeep hse) next wrapper
    | ret =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      obtain ⟨hse', pcs⟩ := hok
      subst hse'
      refine .ret row hse.2 hnp.2 hnp.1 ?_
      rcases pcs with pc | pc
      · exact .inl (BitVec.toNat_inj.mp pc)
      · exact .inr (BitVec.toNat_inj.mp pc)

/-! ### The control invariant -/

/-- Control facts of the read section, at every reached state. -/
structure Skel (h : List Edge) (s : KernelState) : Prop where
  /-- Under a read call, PID 1's visible context is inside the wrapper. -/
  inWrapper : ReadCaller h → ∀ ctx, Control.scrubContext s = some ctx →
    ctx.RIP.toNat ∈ wrapperPCs
  /-- No read call lies below the top frame. -/
  below : ∀ f ∈ (callStack h).tail, ¬ readCall f
  /-- Under a read call, PID 1's saved entry is the wrapper's SYSCALL. -/
  saved : ReadCaller h → ∀ task entry, s.external.task? pid1 = some task →
    Coverage.Carries task.phase entry → entry.returnPoint.rip = 0x4000d0
  /-- In the read site, PID 1's visible PC is one of `regionPCs`. -/
  region : siteAt h s = .readFrame → ∀ ctx, Control.scrubContext s = some ctx →
    ctx.RIP.toNat ∈ regionPCs
  /-- In the read site, PID 1 is inside the wrapper only under a read call. -/
  siteWrapper : siteAt h s = .readFrame → ∀ ctx, Control.scrubContext s = some ctx →
    ctx.RIP.toNat ∈ wrapperPCs → ReadCaller h
  /-- In the read site, PID 1 has a saved entry only under a read call. -/
  siteSaved : siteAt h s = .readFrame → ∀ task entry, s.external.task? pid1 = some task →
    Coverage.Carries task.phase entry → ReadCaller h

theorem Skel.boot {b s} (loaded : sBoot installed gateElf b = some s) : Skel [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  have noCaller : ¬ ReadCaller [] := by
    intro rc
    obtain ⟨f, head, _⟩ := readCaller_iff.mp rc
    simp [callStack] at head
  have noSite : siteAt [] s ≠ .readFrame := by
    intro site
    have entered : enterSite s = some .readFrame := by
      cases e : enterSite s with
      | none => simp [siteAt, e] at site
      | some x => simp [siteAt, e] at site; rw [site]
    have rip := rip_of_enterSite_readFrame entered
    rw [bm.entry] at rip
    revert rip
    decide
  exact ⟨fun rc => (noCaller rc).elim, by simp [callStack], fun rc => (noCaller rc).elim,
    fun site => (noSite site).elim, fun site => (noSite site).elim, fun site => (noSite site).elim⟩

/-- The targets of the two RETs of the region. -/
theorem ret_target_of {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (skel : Skel h s) (site : siteAt h s = .readFrame)
    (retTop : Pid1Phase.RetSuccessor s → ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation)
    (mainRet : ∀ {f tail}, s.RIP = 0x4009b4 → callStack h = f :: tail → f.continuation = 0x40000f)
    (ret : Pid1Phase.RetSuccessor s) (pc : s.RIP = 0x4000d0 ∨ s.RIP = 0x4009b4) :
    stackTop s = 0x400b7e ∨ stackTop s = 0x400cf0 ∨ stackTop s = 0x40000f := by
  obtain ⟨f, tail, head, top⟩ := retTop ret
  rcases pc with pc | pc
  · have rc := skel.siteWrapper site _ (Control.activeContext active.1 active.2)
      (by change s.RIP.toNat ∈ wrapperPCs; rw [pc]; decide)
    obtain ⟨g, top', call⟩ := readCaller_iff.mp rc
    rw [head] at top'
    cases Option.some.inj top'
    rcases readCall_continuation (h := h) (by rw [head]; exact List.mem_cons_self) call with
      ⟨_, cont⟩ | ⟨_, cont⟩
    · exact .inl (top.trans cont)
    · exact .inr (.inl (top.trans cont))
  · exact .inr (.inr (top.trans (mainRet pc head)))

/-- The control invariant across a selected PID-1 instruction. -/
theorem Skel.run_of {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (switch : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (retTop : Pid1Phase.RetSuccessor s → ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation)
    (mainRet : ∀ {f tail}, s.RIP = 0x4009b4 → callStack h = f :: tail → f.continuation = 0x40000f)
    (skel : Skel h s) : Skel (h ++ [⟨s, .run i, u, es⟩]) u := by
  have here : Control.scrubContext s = some (Machine.ThreadContext.capture s) :=
    Control.activeContext active.1 active.2
  have ran := pid1_run_row_or_syscall inv active step
  -- a push is never made under a read call
  have fresh : ∀ f, stackChange ⟨s, .run i, u, es⟩ = .push f → ¬ ReadCaller h := by
    intro f push rc
    have inW : s.RIP.toNat ∈ wrapperPCs := skel.inWrapper rc _ here
    cases region_run_of inv active step switch (wrapper_region inW) with
    | sys _ _ _ _ _ _ keep => rw [keep] at push; cases push
    | plain _ keep _ _ => rw [keep] at push; cases push
    | call _ _ _ _ outside _ => exact outside inW
    | ret _ pop _ _ _ => rw [pop] at push; cases push
  -- under a read call at the target, the source is in the wrapper or is the call
  have under : ReadCaller (h ++ [⟨s, .run i, u, es⟩]) →
      (stackChange ⟨s, .run i, u, es⟩ = .keep ∧ ReadCaller h ∧ s.RIP.toNat ∈ wrapperPCs) ∨
      (∃ len, stackChange ⟨s, .run i, u, es⟩ = .push ⟨⟨s, .run i, u, es⟩, len⟩ ∧
        (s.RIP.toNat = ReleasePC.headerRead ∨ s.RIP.toNat = ReleasePC.bodyRead)) := by
    intro rc
    rcases readCaller_snoc skel.below rc with ⟨keep, old⟩ | ⟨f, push, call⟩
    · exact .inl ⟨keep, old, skel.inWrapper old _ here⟩
    · obtain ⟨edge, _⟩ := push_edge push
      obtain ⟨fe, fl⟩ := f
      cases (show fe = _ from edge)
      exact .inr ⟨fl, push, call⟩
  have regionOf : s.RIP.toNat ∈ wrapperPCs ∨
      (s.RIP.toNat = ReleasePC.headerRead ∨ s.RIP.toNat = ReleasePC.bodyRead) →
      s.RIP.toNat ∈ regionPCs := by
    rintro (inW | pc | pc)
    · exact wrapper_region inW
    · rw [pc]; decide
    · rw [pc]; decide
  refine ⟨?_, below_snoc skel.below fresh, ?_, ?_, ?_, ?_⟩
  · -- inWrapper
    intro rc ctx vis
    rcases under rc with ⟨keep, _, inW⟩ | ⟨len, push, pcs⟩
    · cases region_run_of inv active step switch (wrapper_region inW) with
      | sys task entry _ found phase _ _ =>
        rw [hidden_of_carries found (Or.inl phase)] at vis
        cases vis
      | plain row _ _ wrapper =>
        cases visible_selected (selected_of_row row active) vis
        exact wrapper.mpr inW
      | call _ _ _ _ outside _ => exact (outside inW).elim
      | ret _ pop _ _ _ => rw [pop] at keep; cases keep
    · cases region_run_of inv active step switch (regionOf (.inr pcs)) with
      | sys _ _ _ _ _ _ keep => rw [keep] at push; cases push
      | plain _ keep _ _ => rw [keep] at push; cases push
      | call row _ _ _ _ wrapper =>
        cases visible_selected (selected_of_row row active) vis
        exact wrapper.mpr pcs
      | ret _ pop _ _ _ => rw [pop] at push; cases push
  · -- saved
    intro rc task entry found carries
    rcases ran with row | ⟨saved, issuedEntry, lookup, phase, issued⟩
    · exact (Sub.Pid1Stack.noCarries_of_selected (selected_of_row row active) found carries).elim
    · cases Option.some.inj (lookup.symm.trans found)
      rw [phase] at carries
      cases carries_syscall carries
      obtain ⟨keeps, only⟩ := syscall_row issued.site
      have keep : stackChange ⟨s, .run i, u, es⟩ = .keep := stackChange_of_keepPC keeps
      have inW := skel.inWrapper ((readCaller_keep keep).mp rc) _ here
      have pc : s.RIP = 0x4000ce := only inW
      rw [issued.ret, pc]
      rfl
  · -- region
    intro site ctx vis
    rcases ran with row | ⟨saved, issuedEntry, lookup, phase, _⟩
    · have selU := selected_of_row row active
      cases visible_selected selU vis
      change u.RIP.toNat ∈ regionPCs
      rcases site_snoc site with ⟨_, pc⟩ | ⟨quiet, old⟩
      · rw [pc]; decide
      · have exits : u.RIP.toNat ∈ regionPCs ∨ u.RIP.toNat ∈ exitSites → u.RIP.toNat ∈ regionPCs := by
          rintro (ok | out)
          · exact ok
          · obtain ⟨x, entered, _⟩ := enterSite_exit selU out
            rw [quiet] at entered
            cases entered
        cases region_run_of inv active step switch (skel.region old _ here) with
        | sys task entry _ found phase _ _ =>
          exact (Sub.Pid1Stack.noCarries_of_selected selU found (Or.inl phase)).elim
        | plain _ _ next _ => exact exits next
        | call _ _ _ next _ _ => exact exits next
        | ret _ _ top retSite pcs =>
          rw [top]
          rcases ret_target_of inv active skel old retTop mainRet retSite pcs with t | t | t <;> rw [t] <;> decide
    · rw [hidden_of_carries lookup (Or.inl phase)] at vis
      cases vis
  · -- siteWrapper
    intro site ctx vis inW
    rcases ran with row | ⟨saved, issuedEntry, lookup, phase, _⟩
    · have selU := selected_of_row row active
      cases visible_selected selU vis
      change u.RIP.toNat ∈ wrapperPCs at inW
      rcases site_snoc site with ⟨_, pc⟩ | ⟨quiet, old⟩
      · rw [pc] at inW
        exact absurd inW (by decide)
      · cases region_run_of inv active step switch (skel.region old _ here) with
        | sys task entry _ found phase _ _ =>
          exact (Sub.Pid1Stack.noCarries_of_selected selU found (Or.inl phase)).elim
        | plain _ keep _ wrapper =>
          exact (readCaller_keep keep).mpr (skel.siteWrapper old _ here (wrapper.mp inW))
        | call _ len push _ _ wrapper =>
          refine readCaller_iff.mpr ⟨⟨⟨s, .run i, u, es⟩, len⟩, ?_, wrapper.mp inW⟩
          rw [callStack_snoc, push]
          rfl
        | ret _ _ top retSite pcs =>
          rw [top] at inW
          rcases ret_target_of inv active skel old retTop mainRet retSite pcs with t | t | t <;>
            (rw [t] at inW; exact absurd inW (by decide))
    · rw [hidden_of_carries lookup (Or.inl phase)] at vis
      cases vis
  · -- siteSaved
    intro site task entry found carries
    rcases ran with row | ⟨saved, issuedEntry, lookup, phase, _⟩
    · exact (Sub.Pid1Stack.noCarries_of_selected (selected_of_row row active) found carries).elim
    · rcases site_snoc site with ⟨selU, _⟩ | ⟨_, old⟩
      · exact (Sub.Pid1Stack.noCarries_of_selected selU found carries).elim
      · cases region_run_of inv active step switch (skel.region old _ here) with
        | sys _ _ pc _ _ _ keep =>
          exact (readCaller_keep keep).mpr (skel.siteWrapper old _ here
            (by change s.RIP.toNat ∈ wrapperPCs; rw [pc]; decide))
        | plain row _ _ _ =>
          exact (Sub.Pid1Stack.noCarries_of_selected (selected_of_row row active) found carries).elim
        | call row _ _ _ _ _ =>
          exact (Sub.Pid1Stack.noCarries_of_selected (selected_of_row row active) found carries).elim
        | ret row _ _ _ _ =>
          exact (Sub.Pid1Stack.noCarries_of_selected (selected_of_row row active) found carries).elim

theorem Skel.run (p : Premises) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (skel : Skel h s) : Skel (h ++ [⟨s, .run i, u, es⟩]) u := by
  exact Skel.run_of inv active step (p.switch inv active) (ret_top p inv active)
    (fun pc head => Receive.gate_main_ret_frame p.onlyStart @Pid1Phase.reply @Pid1Phase.resume
      p.liveFrames p.retAligned p.machine inv active pc head) skel

/-- The control invariant across every other edge. -/
theorem Skel.other_of {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (skel : Skel h s) : Skel (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have callers : ReadCaller (h ++ [⟨s, d, u, es⟩]) ↔ ReadCaller h := readCaller_keep keep
  -- a completed entry returns into the wrapper
  have completed : ReadCaller h → ∀ ctx, Control.scrubContext u = some ctx →
      Control.scrubContext s = some ctx ∨ ctx.RIP.toNat = 0x4000d0 := by
    intro rc ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact .inl old
    · right
      change (entry.complete v).RIP.toNat = _
      rw [syscallComplete_rip, skel.saved rc task entry found carries]
      rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rc ctx vis
    rcases completed (callers.mp rc) ctx vis with old | pc
    · exact skel.inWrapper (callers.mp rc) ctx old
    · rw [pc]; decide
  · rw [callStack_snoc, keep]
    exact skel.below
  · intro rc task entry found carries
    obtain ⟨old, was, held⟩ := frame.carries task entry found carries
    exact skel.saved (callers.mp rc) old entry was held
  · intro site ctx vis
    rcases site_snoc site with ⟨selU, pc⟩ | ⟨_, old⟩
    · cases visible_selected selU vis
      change u.RIP.toNat ∈ regionPCs
      rw [pc]; decide
    · rcases frame.visible ctx vis with seen | ⟨task, entry, v, found, carries, rfl⟩
      · exact skel.region old ctx seen
      · have rc := skel.siteSaved old task entry found carries
        change (entry.complete v).RIP.toNat ∈ regionPCs
        rw [syscallComplete_rip, skel.saved rc task entry found carries]
        decide
  · intro site ctx vis inW
    rcases site_snoc site with ⟨selU, pc⟩ | ⟨_, old⟩
    · cases visible_selected selU vis
      change u.RIP.toNat ∈ wrapperPCs at inW
      rw [pc] at inW
      exact absurd inW (by decide)
    · rcases frame.visible ctx vis with seen | ⟨task, entry, v, found, carries, rfl⟩
      · exact callers.mpr (skel.siteWrapper old ctx seen inW)
      · exact callers.mpr (skel.siteSaved old task entry found carries)
  · intro site task entry found carries
    rcases site_snoc site with ⟨selU, _⟩ | ⟨_, old⟩
    · exact (Sub.Pid1Stack.noCarries_of_selected selU found carries).elim
    · obtain ⟨prev, was, held⟩ := frame.carries task entry found carries
      exact callers.mpr (skel.siteSaved old prev entry was held)

theorem Skel.other (p : Premises) {h s w d u es} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (skel : Skel h s) : Skel (h ++ [⟨s, d, u, es⟩]) u := by
  exact Skel.other_of inv (p.machine inv) step notOwn skel

/-- The control invariant at every reached state. -/
theorem skel (p : Premises) {h s w} (inv : Invariant installed h s w) : Skel h s := by
  refine (History.historyOfInvariant (A := Skel) (fun _ loaded => Skel.boot loaded) ?_ inv).1
  intro h e held _ w source step
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    exact Skel.run p source active step held
  · exact Skel.other p source step (fun i eq sel => own ⟨i, eq, sel⟩) held

/-! ### The read site's saved entries -/

/-- `SiteReadCaller` from the main-proof facts; it holds for every saved entry, whatever its number. -/
theorem siteReadCaller_of (p : Premises) : SiteReadCaller :=
  fun inv site found carries _ => (skel p inv).siteSaved site _ _ found carries

/-! ### Arrivals at the walk's PCs and at the fail entry -/

/-- The gate successor census covers every selected arrival except a return. A crypto return
also supplies its frame and continuation. Only the current switch index and RET need stack facts. -/
theorem lands_from_or_returns (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (reached : ∀ n ∈ tgts, ReleasePC.reached n = true)
    {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (switch : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (retTop : Pid1Phase.RetSuccessor s →
      ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨ ∃ f tail, callStack h = f :: tail ∧ u.RIP = f.continuation := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
    have hok := List.all_eq_true.mp sweep (s.RIP, kind) hmem
    refine Classical.byContradiction fun none => ?_
    have src : s.RIP.toNat ∉ srcs := fun mem => none (.inl mem)
    have srcb : srcs.contains s.RIP.toNat = false := by
      cases c : srcs.contains s.RIP.toNat with
      | false => rfl
      | true => exact (src (List.contains_iff_mem.mp c)).elim
    have hspec := hspecFn inv active rfl step
    dsimp only [intoOk] at hok
    rw [srcb] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    have miss {n : Nat} (ok : (!tgts.contains n) = true) (at_ : u.RIP.toNat = n) : False := by
      rw [← at_, List.contains_iff_mem.mpr target] at ok
      cases ok
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := hspec
      exact Sub.Pid1Stack.noCarries_of_selected selU found (Or.inl phase)
    | ord se np =>
      obtain ⟨row, hse, hnp⟩ := hspec
      cases np with
      | fall nxt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | branch tgt fallOpt =>
        cases fallOpt with
        | none =>
          rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
          · exact miss hok (congrArg BitVec.toNat ht)
          · cases hbad
        | some fl =>
          simp only [Bool.and_eq_true] at hok
          rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
          · exact miss hok.1 (congrArg BitVec.toNat ht)
          · cases Option.some.inj hf
            exact miss hok.2 (congrArg BitVec.toNat hrip)
      | callDirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | callIndirect tgt => exact miss hok (congrArg BitVec.toNat hnp.1)
      | rep fl =>
        simp only [Bool.and_eq_true] at hok
        rcases hnp.2.2.2 with hsame | hf
        · exact miss hok.1 (congrArg BitVec.toNat hsame)
        · exact miss hok.2 (congrArg BitVec.toNat hf)
      | switch j =>
        obtain ⟨hrip, hbound⟩ := hnp
        have hlt := switch j hrip
        have one := List.all_eq_true.mp hok (j.index s).toNat (List.mem_range.mpr hlt)
        exact miss one (congrArg BitVec.toNat (hbound hlt).1)
      | ret =>
        obtain ⟨f, tail, head, top⟩ := retTop hnp.1
        exact none (.inr ⟨f, tail, head, hnp.2.trans top⟩)
  · obtain ⟨_, _, _, hstk⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    rcases hstk with ⟨unreached, _, _⟩ | ⟨pre, e, suffix, im, ret, _, _, stack, cont, _, rip, _⟩
    · rw [reached _ target] at unreached
      cases unreached
    · exact .inr ⟨⟨e, 5⟩, _, stack, rip.trans cont.symm⟩

/-- The call census identifies the top frame when a return lands among the targets. -/
theorem lands_from_or_read_return (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : All.allEntries.all (callOk tgts) = true)
    (reached : ∀ n ∈ tgts, ReleasePC.reached n = true)
    {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (switch : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (retTop : Pid1Phase.RetSuccessor s →
      ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨
      ∃ f tail, callStack h = f :: tail ∧ readCall f ∧ u.RIP = f.continuation := by
  rcases lands_from_or_returns srcs tgts sweep reached inv active step switch retTop selU target with
    member | ⟨f, tail, head, rip⟩
  · exact .inl member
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
        rw [rip]; exact value
      rw [← eq]; exact target
    simp only [callOk, landed, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at ok
    exact .inr ⟨f, tail, head, ok, rip⟩

/-- A selected PID-1 instruction that lands on one of `tgts` starts at one of `srcs`, or is the
RET of a read call. -/
theorem into_gen (p : Premises) (srcs tgts : List Nat)
    (sweep : All.allEntries.all (intoOk srcs tgts) = true)
    (calls : All.allEntries.all (callOk tgts) = true)
    (bounds : ∀ n ∈ tgts, ReleasePC.reached n = true ∧ n < 0x4011a0)
    {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ tgts) :
    s.RIP.toNat ∈ srcs ∨
      ∃ f tail, callStack h = f :: tail ∧ readCall f ∧ u.RIP = f.continuation :=
  lands_from_or_read_return srcs tgts sweep calls (fun n mem => (bounds n mem).1) inv active step
    (p.switch inv active) (ret_top p inv active) selU target

/-- A selected PID-1 instruction that lands on one of the walk's PCs starts at one of its
sources. -/
theorem into_walk (p : Premises) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (target : u.RIP.toNat ∈ walkPCs) : s.RIP.toNat ∈ sourcePCs := by
  rcases into_gen p sourcePCs walkPCs allEntries_intoWalk allEntries_callWalk
    (fun _ mem => walk_reached mem) inv active step selU target with src | ⟨f, tail, head, call, _⟩
  · exact src
  · have rc : ReadCaller h := readCaller_iff.mpr ⟨f, by rw [head]; rfl, call⟩
    exact wrapper_source ((skel p inv).inWrapper rc _ (Control.activeContext active.1 active.2))

end ProvableZdr.Gate.Proof.Pid1Entries
