import ProvableZdr.Gate.Proof.Sub.CryptoLate.LoadScalarBand
import ProvableZdr.Gate.Proof.ReadySealCaller
import ProvableZdr.Gate.Contracts.CallSetup.IndexedArrival
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherSource
import ProvableZdr.Gate.Contracts.CallSetup.PhaseSessionMachine
import ProvableZdr.Gate.Contracts.Receive.LoadArrival
import ProvableZdr.Gate.Contracts.Receive.PhaseSession
import ProvableZdr.Gate.Contracts.CallSetup.LateFacts
import ProvableZdr.Gate.Contracts.CallSetup.LoadDispatchCensus
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P03
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P2
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400014
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00
import ProvableZdr.Gate.Proof.WriteCensus.SpecialRows

/-! # The LOAD caller trace up to the tag branch

At LOAD's tag branch 0x401dcc the history ends with one main caller's four
argument instructions, its CALL, record_phase, gate_phase's prologue, the
dispatcher (MOV, LEA, CMP, JA, indexed JMP) and the tag CMP at 0x401dc5
(`load_arm_history`). The indexed JMP reached 0x401dc5 only from row 3, so the
caller loaded opcode 4: it is LOAD's caller at 0x400fb8 (`load_arm_site`).
Its 22 instructions write only stack slots far below the session scalar, and
the intervening decisions keep the solo process view (`load_arm_scalar`). -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open CryptoBridge Census CallSetup WriteCensus

set_option maxRecDepth 16384

/-! ### Generic trace tools -/

theorem ScalarValid.of_sameView {s u} (view : SameProcessView s u) (old : ScalarValid s) :
    ScalarValid u := by
  obtain ⟨sk,valid,size,bytes⟩ := old
  refine ⟨sk,valid,size,?_⟩
  have task : u.external.task? = s.external.task? := by
    funext t; simp only [KernelData.task?, view.tasks]
  have space : u.external.space? = s.external.space? := by
    funext t; simp only [KernelData.space?, view.spaces]
  unfold bytesAt memory at *
  rw [task, space, view.backing]
  exact bytes

/-- `dispatcher_solo` from an empty child slot instead of the PC window. -/
theorem solo_of_noChild {h w s} (ep : Endpoint installed h s w) (selected : Control.selected s)
    (child : outstandingChild h = none) : Solo pid1 s := by
  have domain : ProcessDomain s.external none := child ▸ ep.refined.lifetime.domain
  obtain ⟨t, found, user⟩ := (Option.any_eq_true _ _).mp selected.2
  exact ⟨selected.1, ⟨t,found,by cases p : t.phase <;> simp_all [Task.Phase.isUser]⟩,
    domain.onlyTask, domain.noExternalZombie ep.pid1Process⟩

theorem path_head_inv {a tail t pre w} (path : DispatcherPath a tail t)
    (inv : Invariant installed (pre ++ tail) t w) : ∃ v, Invariant installed pre a v := by
  cases path with
  | nil => exact ⟨w, by simpa using inv⟩
  | @cons _ d u es rest _ step _ _ =>
    obtain ⟨v, arch⟩ := inv.prefix pre.length ⟨a, d, u, es⟩ (by simp)
    exact ⟨v, by simpa using arch⟩

/-- Replay recorded PID-1 instructions across intervening decisions with a
predicate on the whole state; each recorded step sees `Q` of its source history. -/
theorem state_on_trace_when {n : Nat} (pc : Nat → BitVec 64) (tag : Nat → KernelState → Prop)
    (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (run : ∀ (j : Fin n) {h s w i u es h' w'}, Q h → Invariant installed h s w →
      Invariant installed h' u w' → Control.selected s → s.RIP = pc j → tag j s →
      Engine.step P s (.run i) = .next u es → tag (j.val+1) u)
    (idle : ∀ (j : Nat) {h s w d u es}, Invariant installed h s w →
      parentInstruction ⟨s,d,u,es⟩ = none → Engine.step P s d = .next u es → tag j s → tag j u)
    {a body t w pre} (path : DispatcherPath a body t) (q : Q (pre ++ body))
    (inv : Invariant installed (pre ++ body) t w) (k : Nat) (valid : tag k a)
    (size : k + (body.filterMap parentInstruction).length = n)
    (trace : ∀ j, k + j < n → (body.filterMap parentInstruction)[j]? = some (pc (k+j))) :
    tag n t := by
  induction path generalizing pre k with
  | nil =>
    have eq : k = n := by simpa using size
    exact eq ▸ valid
  | @cons a d u es tail t step _ path ih =>
    let e := Edge.mk a d u es
    have later : Invariant installed ((pre ++ [e]) ++ tail) t w := by simpa [e] using inv
    have qLater : Q ((pre ++ [e]) ++ tail) := by simpa [e] using q
    obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [e])
    have src : Invariant installed pre a v := by simpa [e] using archive
    obtain ⟨v',dst⟩ := path_head_inv path later
    change ∀ j, k + j < n → ((e :: tail).filterMap parentInstruction)[j]? = some (pc (k+j)) at trace
    change k + ((e :: tail).filterMap parentInstruction).length = n at size
    cases rec : parentInstruction e with
    | none =>
      exact ih qLater later k (idle k src rec step valid)
        (by simpa [List.filterMap_cons,rec] using size)
        (fun j lt => by simpa [List.filterMap_cons,rec] using trace j lt)
    | some p =>
      simp [rec] at size
      obtain ⟨i,decision,on,ip⟩ := parentInstruction_source rec
      change d = .run i at decision
      subst d
      have head : p = pc k := Option.some.inj (by simpa [List.filterMap_cons,rec] using trace 0 (by omega))
      have next := run ⟨k,by omega⟩ (trunc (trunc qLater)) src dst on (ip.trans head) valid step
      apply ih qLater later (k+1) next (by omega)
      intro j lt
      simpa [List.filterMap_cons,rec,Nat.add_assoc,Nat.add_comm 1 j] using trace (j+1) (by omega)

/-- Prepend the history of the first recorded instruction's source state. -/
theorem extend_history_on {Q : List (BitVec 64) → Prop} {first : BitVec 64} {pcs : List (BitVec 64)}
    {h s w} (inv : Invariant installed h s w)
    (history : ∃ past body, h = past ++ body ∧ body.filterMap parentInstruction = first :: pcs ∧
      ∀ e ∈ body, ∃ a, parentAt e.before a)
    (back : ∀ {g rest t v}, h = g ++ rest → Invariant installed g t v → Control.selected t → t.RIP = first →
      ∃ earlier, Q earlier ∧ ∃ past body, g = past ++ body ∧
        body.filterMap parentInstruction = earlier ∧ ∀ e ∈ body, ∃ a, parentAt e.before a) :
    ∃ earlier, Q earlier ∧ ∃ past body, h = past ++ body ∧
      body.filterMap parentInstruction = earlier ++ first :: pcs ∧
      ∀ e ∈ body, ∃ a, parentAt e.before a := by
  obtain ⟨past,body,split,trace,visible⟩ := history
  obtain ⟨idle,e,rest,parts,_,atFirst,later⟩ := List.filterMap_eq_cons_iff.mp trace
  have cut : h = (past ++ idle) ++ e :: rest := by rw [split,parts,List.append_assoc]
  have dst := cut ▸ inv
  obtain ⟨v,archive⟩ := dst.prefix (past ++ idle).length e (by simp)
  have src : Invariant installed (past ++ idle) e.before v := by
    simpa only [List.take_append_of_le_length (Nat.le_refl _),List.take_length] using archive
  obtain ⟨_,_,on,atPC⟩ := parentInstruction_source atFirst
  obtain ⟨earlier,q,front,mid,midCut,midTrace,midVisible⟩ := back cut src on atPC
  refine ⟨earlier,q,front,mid ++ e :: rest,?_,?_,?_⟩
  · rw [cut,midCut,List.append_assoc]
  · rw [List.filterMap_append,midTrace,List.filterMap_cons,atFirst,later]
  · intro x mem
    exact (List.mem_append.mp mem).elim (midVisible x)
      (fun inBody => visible x (parts ▸ List.mem_append_right idle inBody))

/-- Prepend the history of the first recorded instruction's source state. -/
theorem extend_history {Q : List (BitVec 64) → Prop} {first : BitVec 64} {pcs : List (BitVec 64)}
    {h s w} (inv : Invariant installed h s w)
    (history : ∃ past body, h = past ++ body ∧ body.filterMap parentInstruction = first :: pcs ∧
      ∀ e ∈ body, ∃ a, parentAt e.before a)
    (back : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = first →
      ∃ earlier, Q earlier ∧ ∃ past body, h = past ++ body ∧
        body.filterMap parentInstruction = earlier ∧ ∀ e ∈ body, ∃ a, parentAt e.before a) :
    ∃ earlier, Q earlier ∧ ∃ past body, h = past ++ body ∧
      body.filterMap parentInstruction = earlier ++ first :: pcs ∧
      ∀ e ∈ body, ∃ a, parentAt e.before a :=
  extend_history_on inv history (fun _ src on atPC => back src on atPC)

/-- The first recorded instruction of a visible suffix that ends outside the
child window: its source invariant, an empty child slot and the remaining path. -/
theorem trace_start_split {h s w pre body} {first : BitVec 64} {rest : List (BitVec 64)}
    (inv : Invariant installed h s w) (sel : Control.selected s) (noChild : ¬ ChildWindow s.RIP.toNat)
    (split : h = pre ++ body) (recorded : body.filterMap parentInstruction = first :: rest)
    (visible : ∀ x ∈ body, ∃ addr, parentAt x.before addr) :
    ∃ (front : List Edge) (e : Edge) (tail : List Edge) (v : Cursor), h = front ++ e :: tail ∧
      Invariant installed front e.before v ∧ Control.selected e.before ∧ e.before.RIP = first ∧
      outstandingChild front = none ∧ Invariant installed (front ++ e :: tail) s w ∧
      DispatcherPath e.before (e :: tail) s ∧ (e :: tail).filterMap parentInstruction = first :: rest := by
  obtain ⟨idle,e,tail,parts,silent,atFirst,later⟩ := List.filterMap_eq_cons_iff.mp recorded
  have filtered : (e :: tail).filterMap parentInstruction = first :: rest := by
    rw [List.filterMap_cons,atFirst,later]
  have cut : h = (pre ++ idle) ++ e :: tail := by rw [split,parts,List.append_assoc]
  have dst := cut ▸ inv
  obtain ⟨v,archive⟩ := dst.prefix (pre ++ idle).length e (by simp)
  have src : Invariant installed (pre ++ idle) e.before v := by
    simpa only [List.take_append_of_le_length (Nat.le_refl _),List.take_length] using archive
  obtain ⟨_,_,on,marker⟩ := parentInstruction_source atFirst
  have endEmpty : outstandingChild h = none := by
    cases child : outstandingChild h with
    | none => rfl
    | some tid => exact (noChild (inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2)).elim
  have empty : outstandingChild (pre ++ idle) = none :=
    (outstanding_visible_suffix (pre := pre ++ idle)
      (fun x (mem : x ∈ e :: tail) => visible x (parts ▸ List.mem_append_right idle mem))).symm.trans
        (cut ▸ endEmpty)
  obtain ⟨step,path⟩ := last_segment (e := e) dst.reached
  have all : DispatcherPath e.before (e :: tail) s := by cases e; exact .cons step (fun _ => trivial) path
  exact ⟨pre ++ idle,e,tail,v,cut,src,on,marker,empty,dst,all,filtered⟩

theorem trace_start {h s w pre body} {first : BitVec 64} {rest : List (BitVec 64)}
    (inv : Invariant installed h s w) (sel : Control.selected s) (noChild : ¬ ChildWindow s.RIP.toNat)
    (split : h = pre ++ body) (recorded : body.filterMap parentInstruction = first :: rest)
    (visible : ∀ x ∈ body, ∃ addr, parentAt x.before addr) :
    ∃ (front : List Edge) (e : Edge) (tail : List Edge) (v : Cursor),
      Invariant installed front e.before v ∧ Control.selected e.before ∧ e.before.RIP = first ∧
      outstandingChild front = none ∧ Invariant installed (front ++ e :: tail) s w ∧
      DispatcherPath e.before (e :: tail) s ∧ (e :: tail).filterMap parentInstruction = first :: rest := by
  obtain ⟨front,e,tail,v,_,rest⟩ := trace_start_split inv sel noChild split recorded visible
  exact ⟨front,e,tail,v,rest⟩

/-! ### The recorded suffix at 0x401dcc -/

def armPCs : List (BitVec 64) :=
  [0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa,
   0x4011b1,0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x401dc5]

def callerTrace (site : CallSetup.PhaseCaller) : List (BitVec 64) :=
  ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++ armPCs

def armPC (site : CallSetup.PhaseCaller) (j : Nat) : BitVec 64 :=
  if j < 5 then site.path.pc j else
    ([0x400014,0x400016,0x400019,0x400020,0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,
      0x4011aa,0x4011b1,0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x401dc5,0x401dcc] : List (BitVec 64)).getD (j-5) 0

theorem armPC_check (site : CallSetup.PhaseCaller) :
    ∀ j : Fin 22, (callerTrace site)[j.val]? = some (armPC site j.val) := by
  cases site <;> decide +kernel

theorem callerTrace_length (site : CallSetup.PhaseCaller) : (callerTrace site).length = 22 := by
  cases site <;> rfl

/-- `load_arm_history` from the classified edges and machine invariants of this history. -/
theorem load_arm_history_on {h s w} (past : PastFacts h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401dcc) :
    ∃ (site : CallSetup.PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction = callerTrace site ∧
      ∀ x ∈ body, ∃ addr, parentAt x.before addr := by
  have awayD : ∀ j : Fin 7, Receive.loadDispatchPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  have arrival : ¬ ExceptionalIncoming h Receive.loadDispatchPath := by
    apply Receive.load_dispatch_arrival_on past.1 inv
    intro pre e post cursor split src step arrived moved
    have pe : PastFacts (pre ++ [e]) := past.within (rest := post) (by rw [split]; simp)
    exact Receive.loadArrivalBounded_on (fun x mem => pe.2 x (List.mem_append_left _ mem)) pe.last
      (PriorTransfers.prefix pe.1) src step arrived moved
  have dispatch := noExceptional_visible_history arrival inv (fun n lt => awayD ⟨n,lt⟩) (k := 6) (by decide)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have dispatchList : (List.range 6).map Receive.loadDispatchPath.pc =
      (0x4011b1 : BitVec 64) :: [0x4011b4,0x4011b7,0x4011ba,0x4011c0,0x401dc5] := by decide +kernel
  rw [dispatchList] at dispatch
  have awayP : ∀ j : Fin 7, Receive.prologuePath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  have prologueList : (List.range 7).map Receive.prologuePath.pc =
      [0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa] := by decide +kernel
  obtain ⟨earlier,isPrologue,history⟩ := extend_history_on
    (Q := fun l => l = [0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa]) inv dispatch
    (by
      intro g rest t v split prior on atPC
      have pg : PastFacts g := past.within split
      refine ⟨_,prologueList,noExceptional_visible_history (p := Receive.prologuePath)
        (Receive.prologue_incoming_on pg.1 prior) prior (fun n lt => awayP ⟨n,lt⟩) (k := 7) (by decide)
        ⟨_,Control.activeContext on.1 on.2,atPC⟩⟩)
  subst isPrologue
  have entry : ∃ past body, h = past ++ body ∧
      body.filterMap parentInstruction = (0x4011a0 : BitVec 64) :: (armPCs.tail) ∧
      ∀ e ∈ body, ∃ a, parentAt e.before a := history
  obtain ⟨_,isCaller,pre,body,split,trace,visible⟩ := extend_history_on
    (Q := fun l => ∃ site : CallSetup.PhaseCaller, l = (List.range 4).map site.path.pc ++
      [site.callPC,0x400014,0x400016,0x400019,0x400020]) inv entry
    (by
      intro g rest t v split prior on atPC
      have pg : PastFacts g := past.within split
      obtain ⟨site,pre,mainBody,mainCut,mainTrace,mainVisible⟩ :=
        (gate_phase_session_history_on pg.1 prior ⟨_,Control.activeContext on.1 on.2,atPC⟩).resolve_right
          (Receive.phaseEntryVisible_on pg.2 prior)
      exact ⟨_,⟨site,rfl⟩,pre,mainBody,mainCut,mainTrace,mainVisible⟩)
  obtain ⟨site,rfl⟩ := isCaller
  exact ⟨site,pre,body,split,trace,visible⟩

/-! ### Only LOAD's caller reaches row 3 -/

private def armOpcodes : CallSetup.PhaseCaller → List (BitVec 32)
  | .attest => [1]
  | .weights => [3]
  | .ready => [0x85]
  | .requestOrEnd => [2,6]
  | .reply => [0x82]
  | .load => [4]

private def armTag (site : CallSetup.PhaseCaller) (j : Nat) (ctx : Machine.ThreadContext) : Prop :=
  if j ≤ 2 then site = .requestOrEnd → (ctx.get .r12).setWidth 32 = 2 ∨ (ctx.get .r12).setWidth 32 = 6
  else if j ≤ 17 then (ctx.get .rdx).setWidth 32 ∈ armOpcodes site
  else if j ≤ 20 then ∃ c ∈ armOpcodes site, ctx.get .rax = (c + 0xffffffff).setWidth 64
  else if j = 21 then ctx.RIP ≠ 0x401dc5
  else False

private theorem addr_attempt (am : AddrMode) (s : KernelState) (q : BitVec 64) (b) :
    am.addr (attemptState s b) q = am.addr s q := by
  cases am with
  | base _ _ => rfl
  | rip _ => rfl
  | sib _ idx _ _ => cases idx <;> rfl
  | abs idx _ _ => cases idx <;> rfl

/-- `lea eax,[rdx-1]` at 0x4011b4. -/
theorem lea4011b4_rax {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011b4) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rax = (((s.regValue .rdx).setWidth 32) + 0xffffffff).setWidth 64 := by
  have holds := (F4011a0P00.row4011b4.step m sel ip run).1
  have hw : u.regValue .rax = _ := holds.writes
  rw [hw, addr_attempt]
  simp only [leaSpec, AddrMode.addr]
  have d : (Disp.d8 255).value = (0xffffffffffffffff : BitVec 64) := by decide
  have r : AddrMode.reg64 2 s = s.regValue .rdx := by
    simp [AddrMode.reg64, Operand.read_reg64]
    rfl
  have key : ∀ x : BitVec 64, BitVec.setWidth 32 (x + 0xffffffffffffffff) =
      BitVec.setWidth 32 x + 0xffffffff := fun x =>
    (BitVec.setWidth_add (i := 32) x 0xffffffffffffffff (by decide)).trans (congrArg _ (by decide))
  rw [d, r, key]

set_option maxRecDepth 8192 in
private theorem arm_other_step (site : CallSetup.PhaseCaller)
    (different : site ≠ .load) (j : Fin 22)
    {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (bound : ∀ jt : GateJumpTable, s.RIP = jt.pc → (jt.index s).toNat < jt.count)
    (pc : s.RIP = armPC site j) (tag : armTag site j (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ armTag site (j.val+1) (Machine.ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  have keep (row : GateEffectSite) (ip : s.RIP = row.pc)
      (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components)
      (old : (s.regValue .rdx).setWidth 32 ∈ armOpcodes site) :
      Control.selected u ∧ (u.regValue .rdx).setWidth 32 ∈ armOpcodes site := by
    have eff := (row.step m on ip step).1
    have same : u.regValue .rdx = s.regValue .rdx := eff.agrees.agree (.reg 2) free rfl
    exact ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),same ▸ old⟩
  have keepRax (row : GateEffectSite) (ip : s.RIP = row.pc)
      (free : Component.reg 0 ∉ (row.effect (attemptState s i.bits)).components)
      (old : ∃ c ∈ armOpcodes site, s.regValue .rax = (c + 0xffffffff).setWidth 64) :
      Control.selected u ∧ ∃ c ∈ armOpcodes site, u.regValue .rax = (c + 0xffffffff).setWidth 64 := by
    have eff := (row.step m on ip step).1
    have same : u.regValue .rax = s.regValue .rax := eff.agrees.agree (.reg 0) free rfl
    exact ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),same ▸ old⟩
  have call (length : gateCallLength s.RIP.toNat = some 5)
      (old : (s.regValue .rdx).setWidth 32 ∈ armOpcodes site) :
      Control.selected u ∧ (u.regValue .rdx).setWidth 32 ∈ armOpcodes site := by
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length length
    have same : u.regValue .rdx = s.regValue .rdx := row.register m on ip step 2 (by decide)
    exact ⟨Receive.selected_of_tables on (row.enter m on ip step).2.2.2.1,same ▸ old⟩
  obtain ⟨n,limit⟩ := j
  match n with
  | 0 =>
    have ext := (phase_load_rdi site m on pc step).1
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    intro req
    subst site
    have eq : u.regValue .r12 = s.regValue .r12 :=
      (F400980P1.row400e89.step m on pc step).1.agrees.agree (.reg 12) (by exact of_decide_eq_true rfl) rfl
    change (u.regValue .r12).setWidth 32 = 2 ∨ (u.regValue .r12).setWidth 32 = 6
    rw [eq]
    exact tag rfl
  | 1 =>
    have ext := (phase_keep_rdi site (pc := site.path.pc 1) List.mem_cons_self m on pc step).1
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    intro req
    subst site
    have eq : u.regValue .r12 = s.regValue .r12 :=
      (F400980P1.row400e90.step m on pc step).1.agrees.agree (.reg 12) (by exact of_decide_eq_true rfl) rfl
    change (u.regValue .r12).setWidth 32 = 2 ∨ (u.regValue .r12).setWidth 32 = 6
    rw [eq]
    exact tag rfl
  | 2 =>
    have ext := (phase_keep_rdi site (pc := site.path.pc 2) (by simp) m on pc step).1
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    change (u.regValue .rdx).setWidth 32 ∈ armOpcodes site
    cases site with
    | attest =>
      rw [show u.regValue .rdx = 1 from (F400980P1.row400d40.step m on pc step).1.writes]
      unfold armOpcodes; decide
    | weights =>
      rw [show u.regValue .rdx = 3 from (F400980P1.row400db6.step m on pc step).1.writes]
      unfold armOpcodes; decide
    | reply =>
      rw [show u.regValue .rdx = 130 from (F400980P1.row400ec3.step m on pc step).1.writes]
      unfold armOpcodes; decide
    | load =>
      rw [show u.regValue .rdx = 4 from (F400980P2.row400fc6.step m on pc step).1.writes]
      unfold armOpcodes; decide
    | ready =>
      rw [show u.regValue .rdx = 0x85 from (F400980P1.row400e3e.step m on pc step).1.writes]
      unfold armOpcodes; decide
    | requestOrEnd =>
      have eq : u.regValue .rdx = ((s.regValue .r12).setWidth 32).setWidth 64 :=
        (F400980P1.row400e97.step m on pc step).1.writes
      have choices : (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6 := tag rfl
      rcases choices with two | six
      · rw [eq,two]; unfold armOpcodes; decide
      · rw [eq,six]; unfold armOpcodes; decide
  | 3 =>
    cases site with
    | attest => exact keep F400980P1.row400d45 pc (by exact of_decide_eq_true rfl) tag
    | weights => exact keep F400980P1.row400dbb pc (by exact of_decide_eq_true rfl) tag
    | reply => exact keep F400980P1.row400ec8 pc (by exact of_decide_eq_true rfl) tag
    | load => exact keep F400980P2.row400fcb pc (by exact of_decide_eq_true rfl) tag
    | requestOrEnd => exact keep F400980P1.row400e9a pc (by exact of_decide_eq_true rfl) tag
    | ready => exact keep F400980P1.row400e43 pc (by exact of_decide_eq_true rfl) tag
  | 4 =>
    apply call _ tag
    rw [pc]; change gateCallLength (site.path.pc 4).toNat = some 5; cases site <;> decide +kernel
  | 5 => exact keep F400014.row400014 pc (by exact of_decide_eq_true rfl) tag
  | 6 => exact keep F400014.row400016 pc (by exact of_decide_eq_true rfl) tag
  | 7 => exact keep F400014.row400019 pc (by exact of_decide_eq_true rfl) tag
  | 8 => exact call (by rw [pc]; exact (by decide +kernel : gateCallLength 0x400020 = some 5)) tag
  | 9 => exact keep F4011a0P00.row4011a0 pc (by exact of_decide_eq_true rfl) tag
  | 10 => exact keep F4011a0P00.row4011a1 pc (by exact of_decide_eq_true rfl) tag
  | 11 => exact keep F4011a0P00.row4011a3 pc (by exact of_decide_eq_true rfl) tag
  | 12 => exact keep F4011a0P00.row4011a5 pc (by exact of_decide_eq_true rfl) tag
  | 13 => exact keep F4011a0P00.row4011a7 pc (by exact of_decide_eq_true rfl) tag
  | 14 => exact keep F4011a0P00.row4011a9 pc (by exact of_decide_eq_true rfl) tag
  | 15 => exact keep F4011a0P00.row4011aa pc (by exact of_decide_eq_true rfl) tag
  | 16 => exact keep F4011a0P00.row4011b1 pc (by exact of_decide_eq_true rfl) tag
  | 17 =>
    have eff := (F4011a0P00.row4011b4.step m on pc step).1
    refine ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),?_⟩
    have mem : (s.regValue .rdx).setWidth 32 ∈ armOpcodes site := tag
    change ∃ c ∈ armOpcodes site, u.regValue .rax = (c + 0xffffffff).setWidth 64
    exact ⟨_,mem,lea4011b4_rax m on pc step⟩
  | 18 => exact keepRax F4011a0P00.row4011b7 pc (by exact of_decide_eq_true rfl) tag
  | 19 =>
    have at19 : s.RIP = 0x4011ba := pc
    obtain ⟨_,ext,regs,_⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) m on
      (at19 ▸ (by decide : 0x400000 ≤ (0x4011ba : BitVec 64).toNat))
      (at19 ▸ (by decide : (0x4011ba : BitVec 64).toNat < 0x407000))
      (at19 ▸ (by decide +kernel : (JumpForm.jcc32 7 0xed).check 0x4011ba = true)) step
    have same : u.regValue .rax = s.regValue .rax := congrArg (fun gprs => gprs[gprIndex 0]) regs
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]),?_⟩
    change ∃ c ∈ armOpcodes site, u.regValue .rax = (c + 0xffffffff).setWidth 64
    rw [same]; exact tag
  | 20 =>
    have at20 : s.RIP = 0x4011c0 := pc
    obtain ⟨tables,_⟩ := dispatcher_jump_frame m on at20 step
    refine ⟨Receive.selected_of_tables on tables,?_⟩
    change u.RIP ≠ 0x401dc5
    intro landed
    have origin := ((indexed_jump_origin inv on .phase at20 (bound .phase at20) step).1 landed).2
    obtain ⟨c,mem,rax⟩ := (tag : ∃ c ∈ armOpcodes site, s.regValue .rax = (c + 0xffffffff).setWidth 64)
    have checks : (armOpcodes site).all (fun c => (c + 0xffffffff).setWidth 64 != (3 : BitVec 64)) = true := by
      cases site <;> first | exact (different rfl).elim | decide +kernel
    have ne := List.all_eq_true.mp checks c mem
    have rax' : s.regValue .rax = (c + 0xffffffff).setWidth 64 := rax
    rw [← rax', origin] at ne
    exact absurd ne (by decide)
  | 21 =>
    have wrong : s.RIP ≠ 0x401dc5 := tag
    exact absurd pc wrong
  | n+22 => omega

/-- `load_arm_site` on a prefix-closed history predicate with `PastFacts`. -/
theorem load_arm_site_when {Q : List Edge → Prop} (L : LateFacts Q) (kept : Receive.Pid1VisibleKept)
    {site : CallSetup.PhaseCaller} {h s w pre body} (q : Q h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401dcc) (split : h = pre ++ body)
    (recorded : body.filterMap parentInstruction = callerTrace site)
    (visible : ∀ x ∈ body, ∃ addr, parentAt x.before addr) : site = .load := by
  apply Classical.byContradiction
  intro different
  have first : body.filterMap parentInstruction = site.path.pc 0 :: (callerTrace site).tail := recorded
  obtain ⟨front,e,tail,v,cut,src,on,marker,empty,dst,all,filtered⟩ :=
    trace_start_split inv sel (by rw [pc]; decide) split first visible
  have qAll : Q (front ++ e :: tail) := cut ▸ q
  have initial : armTag site 0 (Machine.ThreadContext.capture e.before) := by
    intro request
    subst site
    exact Receive.r12_at_request_solo_on (L.past (L.cut q cut)).1 src on marker empty
  have run (j : Fin 22) {h s w i u es} (qh : Q h) (src : Invariant installed h s w) (on : Control.selected s)
      (ip : s.RIP = armPC site j) (tag : armTag site j (Machine.ThreadContext.capture s))
      (st : Engine.step P s (.run i) = .next u es) :
      Control.selected u ∧ armTag site (j.val+1) (Machine.ThreadContext.capture u) :=
    arm_other_step site different j src on (L.bound qh src on) ip tag st
  have filtered' : (e :: tail).filterMap parentInstruction = callerTrace site := filtered
  obtain ⟨final,_,result⟩ := context_on_trace_when (armPC site) (armTag site) Q L.trunc
    (fun q => (L.past q).last) kept run
    all qAll dst 0 (Control.activeContext on.1 on.2) initial
    (by rw [filtered',callerTrace_length])
    (fun j lt => by rw [filtered']; simpa using armPC_check site ⟨j,by omega⟩)
  exact result

/-! ### The scalar along LOAD's caller -/

def walkRsp : Nat → Option (BitVec 64)
  | 5 => some 0x44bf98
  | 8 => some 0x448000
  | 9 => some 0x447ff8
  | 10 => some 0x447ff0
  | 11 => some 0x447fe8
  | 12 => some 0x447fe0
  | 13 => some 0x447fd8
  | 14 => some 0x447fd0
  | _ => none

def walkTag (j : Nat) (s : KernelState) : Prop :=
  Solo pid1 s ∧ ScalarValid s ∧ ∀ v, walkRsp j = some v → stackPtr s = v

private theorem pushAddr_of {s : KernelState} {v : BitVec 64} (sp : stackPtr s = v) :
    pushAddr s = v - 8 := by
  rw [← sp]; rfl

private theorem push_misses {s : KernelState} {p : BitVec 64} (pa : pushAddr s = p)
    (hp : p.toNat + 8 ≤ 0x451040) {wk : WriteKind} (kind : wk = .push ∨ ∃ l, wk = .call l) :
    ∀ n < 32, ¬ wk.MayWrite s (0x451040+n) := by
  intro n _
  have go : ¬ ∃ k < 8, 0x451040 + n = (pushAddr s + BitVec.ofNat 64 k).toNat := by
    rintro ⟨k,hk,eq⟩
    rw [pa] at eq
    have small : k < 2^64 := by omega
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (show p.toNat + k < 2^64 by omega)] at eq
    omega
  rcases kind with rfl | ⟨l,rfl⟩ <;> exact go

private theorem walk_idle (j : Nat) {h s w d u es} (_ : Invariant installed h s w)
    (none : parentInstruction ⟨s,d,u,es⟩ = none) (step : Engine.step P s d = .next u es)
    (tag : walkTag j s) : walkTag j u := by
  obtain ⟨solo,scalar,rsp⟩ := tag
  have other : ∀ i, d = .run i → s.external.current ≠ some pid1 := by
    intro i eq _
    subst eq
    have sel := Receive.selected_of_solo solo
    have some : parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
      simp [parentInstruction, sel.1, sel.2]
    rw [some] at none
    contradiction
  obtain view | bad := solo.interleaving (fun _ _ => False) other step
  · refine ⟨view.solo solo, scalar.of_sameView view, fun v hv => ?_⟩
    have same : stackPtr u = stackPtr s := (congrArg stackPtr view.cpu).trans rfl
    rw [same]; exact rsp v hv
  · exact bad.elim

set_option maxRecDepth 8192 in
private theorem walk_step (j : Fin 22) {h s w i u es h' w'}
    (mainRsp : s.RIP = 0x400fce → s.regValue .rsp = 0x44bfa0) (inv : Invariant installed h s w)
    (dst : Invariant installed h' u w') (on : Control.selected s)
    (pc : s.RIP = armPC .load j) (tag : walkTag j s)
    (step : Engine.step P s (.run i) = .next u es) : walkTag (j.val+1) u := by
  have m := inv.endpoint.refined.machine
  have finish (tables : KernelTables s u)
      (keep : ∀ n < 32, Control.gateByte u (0x451040+n) = Control.gateByte s (0x451040+n))
      (rsp : ∀ v, walkRsp (j.val+1) = some v → stackPtr u = v) : walkTag (j.val+1) u := by
    have solo := tag.1.of_tables tables
    exact ⟨solo, tag.2.1.of_gateBytes dst.endpoint.refined.machine (Receive.selected_of_solo solo) keep, rsp⟩
  have plain (row : GateEffectSite) (ip : s.RIP = row.pc) {p : BitVec 64} (spec : WriteSpec p .none)
      (ip' : s.RIP = p) (rsp : ∀ v, walkRsp (j.val+1) = some v → stackPtr u = v) : walkTag (j.val+1) u :=
    finish (kernelTables_of_effect (row.step m on ip step).1) (fun _ _ => (spec inv on ip' step).1 _ id) rsp
  have push (row : GateEffectSite) (ip : s.RIP = row.pc) {p : BitVec 64} (spec : WriteSpec p .push)
      (ip' : s.RIP = p) {v : BitVec 64} (sp : stackPtr s = v) (hp : (v - 8).toNat + 8 ≤ 0x451040)
      (rsp : ∀ x, walkRsp (j.val+1) = some x → stackPtr u = x) : walkTag (j.val+1) u :=
    finish (kernelTables_of_effect (row.step m on ip step).1)
      (fun n hn => (spec inv on ip' step).1 _ (push_misses (pushAddr_of sp) hp (.inl rfl) n hn)) rsp
  have sp (x : BitVec 64) (fact : walkRsp j.val = some x) : stackPtr s = x := tag.2.2 x fact
  obtain ⟨n,limit⟩ := j
  match n with
  | 0 => exact plain F400980P2.row400fb8 pc W400980P2.write400fb8 pc (fun _ h => by simp [walkRsp] at h)
  | 1 => exact plain F400980P2.row400fbf pc W400980P2.write400fbf pc (fun _ h => by simp [walkRsp] at h)
  | 2 => exact plain F400980P2.row400fc6 pc W400980P2.write400fc6 pc (fun _ h => by simp [walkRsp] at h)
  | 3 => exact plain F400980P2.row400fcb pc W400980P2.write400fcb pc (fun _ h => by simp [walkRsp] at h)
  | 4 =>
    have atCall : s.RIP = 0x400fce := pc
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length (pc := s.RIP)
      (by rw [atCall]; exact (by decide +kernel : gateCallLength 0x400fce = some 5))
    have rsp0 : stackPtr s = 0x44bfa0 := mainRsp atCall
    refine finish (row.enter m on ip step).2.2.2.1
      (fun n hn => (W400980P2.write400fce inv on pc step).1 _
        (push_misses (pushAddr_of rsp0) (by decide) (.inr ⟨5,rfl⟩) n hn)) ?_
    intro v h
    obtain rfl : v = 0x44bf98 := (Option.some.inj h).symm
    rw [(F400980P2.step400fce inv on pc step).2.1.1, rsp0]; decide
  | 5 =>
    refine push F400014.row400014 pc W400014.write400014 pc (sp 0x44bf98 rfl) (by decide) ?_
    intro _ h; simp [walkRsp] at h
  | 6 => exact plain F400014.row400016 pc W400014.write400016 pc (fun _ h => by simp [walkRsp] at h)
  | 7 =>
    refine plain F400014.row400019 pc W400014.write400019 pc ?_
    intro v h
    obtain rfl : v = 0x448000 := (Option.some.inj h).symm
    exact (F400014.step400019 inv on pc step).2.1.1
  | 8 =>
    have atCall : s.RIP = 0x400020 := pc
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length (pc := s.RIP)
      (by rw [atCall]; exact (by decide +kernel : gateCallLength 0x400020 = some 5))
    have rsp0 : stackPtr s = 0x448000 := sp _ rfl
    refine finish (row.enter m on ip step).2.2.2.1
      (fun n hn => (W400014.write400020 inv on pc step).1 _
        (push_misses (pushAddr_of rsp0) (by decide) (.inr ⟨5,rfl⟩) n hn)) ?_
    intro v h
    obtain rfl : v = 0x447ff8 := (Option.some.inj h).symm
    rw [(F400014.step400020 inv on pc step).2.1.1, rsp0]; decide
  | 9 =>
    refine push F4011a0P00.row4011a0 pc W4011a0P00.write4011a0 pc (sp 0x447ff8 rfl) (by decide) ?_
    intro v h
    obtain rfl : v = 0x447ff0 := (Option.some.inj h).symm
    rw [(F4011a0P00.step4011a0 inv on pc step).2.1.1, sp 0x447ff8 rfl]; decide
  | 10 =>
    refine push F4011a0P00.row4011a1 pc W4011a0P00.write4011a1 pc (sp 0x447ff0 rfl) (by decide) ?_
    intro v h
    obtain rfl : v = 0x447fe8 := (Option.some.inj h).symm
    rw [(F4011a0P00.step4011a1 inv on pc step).2.1.1, sp 0x447ff0 rfl]; decide
  | 11 =>
    refine push F4011a0P00.row4011a3 pc W4011a0P00.write4011a3 pc (sp 0x447fe8 rfl) (by decide) ?_
    intro v h
    obtain rfl : v = 0x447fe0 := (Option.some.inj h).symm
    rw [(F4011a0P00.step4011a3 inv on pc step).2.1.1, sp 0x447fe8 rfl]; decide
  | 12 =>
    refine push F4011a0P00.row4011a5 pc W4011a0P00.write4011a5 pc (sp 0x447fe0 rfl) (by decide) ?_
    intro v h
    obtain rfl : v = 0x447fd8 := (Option.some.inj h).symm
    rw [(F4011a0P00.step4011a5 inv on pc step).2.1.1, sp 0x447fe0 rfl]; decide
  | 13 =>
    refine push F4011a0P00.row4011a7 pc W4011a0P00.write4011a7 pc (sp 0x447fd8 rfl) (by decide) ?_
    intro v h
    obtain rfl : v = 0x447fd0 := (Option.some.inj h).symm
    rw [(F4011a0P00.step4011a7 inv on pc step).2.1.1, sp 0x447fd8 rfl]; decide
  | 14 =>
    refine push F4011a0P00.row4011a9 pc W4011a0P00.write4011a9 pc (sp 0x447fd0 rfl) (by decide) ?_
    intro _ h; simp [walkRsp] at h
  | 15 => exact plain F4011a0P00.row4011aa pc W4011a0P00.write4011aa pc (fun _ h => by simp [walkRsp] at h)
  | 16 => exact plain F4011a0P00.row4011b1 pc W4011a0P00.write4011b1 pc (fun _ h => by simp [walkRsp] at h)
  | 17 => exact plain F4011a0P00.row4011b4 pc W4011a0P00.write4011b4 pc (fun _ h => by simp [walkRsp] at h)
  | 18 => exact plain F4011a0P00.row4011b7 pc W4011a0P00.write4011b7 pc (fun _ h => by simp [walkRsp] at h)
  | 19 =>
    have at19 : s.RIP = 0x4011ba := pc
    obtain ⟨_,ext,_,_⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) m on
      (at19 ▸ (by decide : 0x400000 ≤ (0x4011ba : BitVec 64).toNat))
      (at19 ▸ (by decide : (0x4011ba : BitVec 64).toNat < 0x407000))
      (at19 ▸ (by decide +kernel : (JumpForm.jcc32 7 0xed).check 0x4011ba = true)) step
    exact finish (by unfold KernelTables; rw [ext])
      (fun _ _ => (W4011a0P00.write4011ba inv on pc step).1 _ id) (fun _ h => by simp [walkRsp] at h)
  | 20 =>
    have at20 : s.RIP = 0x4011c0 := pc
    exact finish (dispatcher_jump_frame m on at20 step).1
      (fun _ _ => (SpecialRows.w4011c0 inv on at20 step).1 _ id) (fun _ h => by simp [walkRsp] at h)
  | 21 =>
    have at21 : s.RIP = 0x401dc5 := pc
    exact finish (kernelTables_of_effect (F4011a0P03.row401dc5.step m on at21 step).1)
      (fun _ _ => (W4011a0P03.write401dc5 inv on at21 step).1 _ id) (fun _ h => by simp [walkRsp] at h)
  | n+22 => omega

/-- The session scalar at LOAD's tag branch is the one at LOAD's caller, on a prefix-closed
history predicate with `PastFacts`; the main frame's RSP at LOAD's CALL and the scalar at LOAD's
caller are premises at the earlier states. -/
theorem load_arm_scalar_when {Q : List Edge → Prop} (L : LateFacts Q) (kept : Receive.Pid1VisibleKept)
    (mainRsp : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      s.RIP = 0x400fce → s.regValue .rsp = 0x44bfa0)
    (copy : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x400fb8 → ScalarValid s)
    {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401dcc) :
    ScalarValid s := by
  obtain ⟨site,pre,body,split,recorded,visible⟩ := load_arm_history_on (L.past q) inv sel pc
  obtain rfl := load_arm_site_when L kept q inv sel pc split recorded visible
  have first : body.filterMap parentInstruction =
      (0x400fb8 : BitVec 64) :: (callerTrace .load).tail := recorded
  obtain ⟨front,e,tail,v,cut,src,on,marker,empty,dst,all,filtered⟩ :=
    trace_start_split inv sel (by rw [pc]; decide) split first visible
  have qAll : Q (front ++ e :: tail) := cut ▸ q
  have initial : walkTag 0 e.before :=
    ⟨solo_of_noChild src.endpoint on empty, copy (L.cut q cut) src on marker, fun _ h => by simp [walkRsp] at h⟩
  have filtered' : (e :: tail).filterMap parentInstruction = callerTrace .load := filtered
  have result := state_on_trace_when (armPC .load) walkTag Q L.trunc
    (fun j _ _ _ _ _ _ _ _ qh src dst on ip tag st => walk_step j (mainRsp qh src on) src dst on ip tag st)
    (fun j _ _ _ _ _ _ src none st tag => walk_idle j src none st tag)
    all qAll dst 0 initial (by rw [filtered',callerTrace_length])
    (fun j lt => by rw [filtered']; simpa using armPC_check .load ⟨j,by omega⟩)
  exact result.2.1

/-- The session scalar at LOAD's tag branch is the one at LOAD's caller. -/
theorem load_arm_scalar (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (kept : Receive.Pid1VisibleKept) (sb : SwitchBounds) (bounded : Receive.LoadArrivalBounded)
    (mainRsp : ∀ {h s w}, Invariant installed h s w → Control.selected s →
      s.RIP = 0x400fce → s.regValue .rsp = 0x44bfa0)
    (copy : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fb8 → ScalarValid s)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401dcc) :
    ScalarValid s :=
  load_arm_scalar_when LateFacts.pastFacts kept
    (fun _ inv sel pc => mainRsp inv sel pc) (fun _ inv sel pc => copy inv sel pc)
    (PastFacts.of_global machine coverage inv) inv sel pc

end ProvableZdr.Gate.Proof.Sub.CryptoLate
