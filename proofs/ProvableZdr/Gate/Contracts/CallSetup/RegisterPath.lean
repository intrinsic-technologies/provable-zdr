import ProvableZdr.Gate.Contracts.CallSetup.Prefix
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser X86 X86Proofs CryptoBridge

private abbrev Registers := BitVec 5 → BitVec 64
private def regs (s : KernelState) : Registers := fun n => s.GPR[gprIndex n]

private def evalSource (rs : Registers) : RegisterSource → BitVec 64
  | .immediate n => BitVec.ofNat 64 n
  | .stack off => rs 4 + BitVec.ofNat 64 off
  | .copy r => rs (BitVec.ofNat 5 r.fin.val)

private theorem actualSource (s : KernelState) (src : RegisterSource) :
    evalSource (regs s) src = src.value s := by
  cases src with
  | immediate => rfl
  | stack => rfl
  | copy r => cases r <;> rfl

private def assign (rs : Registers) (row : RegisterMove) : Registers :=
  fun n => if n = row.dst then evalSource rs row.src else rs n

private def startPC (rows : List RegisterMove) (finish : BitVec 64) : BitVec 64 :=
  match rows with
  | [] => finish
  | row :: _ => BitVec.ofNat 64 row.pc

/-- A consecutive sequence of the measured instructions ending immediately
before the indicated CALL. -/
private def consecutive : List RegisterMove → BitVec 64 → Bool
  | [], _ => true
  | row :: rows, finish => row ∈ abiRegisterMoves && BitVec.ofNat 64 row.pc != finish &&
    (BitVec.ofNat 64 row.pc + BitVec.ofNat 64 row.size == startPC rows finish) &&
    consecutive rows finish

private def sameMem (s t : KernelState) : Prop :=
  ∀ a n, memory t pid1 a n = memory s pid1 a n

private theorem mem_view {s t} (view : SameProcessView s t) : sameMem s t := by
  intro a n
  simp only [memory, KernelData.task?, KernelData.space?, view.tasks, view.spaces, view.backing]

/-- Run the verified register assignments along a recorded segment. The only
restriction on the intervening decisions is that none executes the target
CALL before the end of the segment. -/
private theorem follow {s steps t} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (machine : ∀ e ∈ steps, ∃ h, Control.MachineControl h e.before)
    (rows : List RegisterMove) (finish : BitVec 64) (ok : consecutive rows finish)
    (start : s.RIP = startPC rows finish) (endPC : t.RIP = finish)
    (first : ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ≠ finish) :
    regs t = rows.foldl assign (regs s) ∧ sameMem s t := by
  induction path generalizing rows with
  | nil =>
    cases rows with
    | nil => exact ⟨rfl, fun _ _ => rfl⟩
    | cons row rows =>
      simp only [consecutive, Bool.and_eq_true, bne_iff_ne] at ok
      exact (ok.1.1.2 (start.symm.trans endPC)).elim
  | @cons k d u es tail t step _ rest ih =>
    have restMachine := fun e (mem : e ∈ tail) => machine e (List.mem_cons_of_mem _ mem)
    have restFirst := fun e (mem : e ∈ tail) => first e (List.mem_cons_of_mem _ mem)
    by_cases ran : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := ran
      cases rows with
      | nil => exact (first _ List.mem_cons_self i rfl start).elim
      | cons row rows =>
        simp only [consecutive, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at ok
        have member : row ∈ abiRegisterMoves := ok.1.1.1
        have small : ∀ r ∈ abiRegisterMoves, r.pc < 2^64 := by decide +kernel
        have pc : k.RIP.toNat = row.pc := by
          rw [start]; exact Nat.mod_eq_of_lt (small row member)
        obtain ⟨h,m⟩ := machine _ List.mem_cons_self
        obtain ⟨task,pid,phase⟩ := solo.user
        have active : Control.selected k := ⟨solo.current, by simp [pid,phase,Task.Phase.isUser]⟩
        obtain ⟨v, run, nextPC, set, tables, kept, _⟩ := register_step m active row member pc i
        obtain ⟨rfl, _⟩ := Step.Result.next.inj (run.symm.trans step)
        have next : v.RIP = startPC rows finish := by
          rw [nextPC, start]; exact ok.1.2
        have update : regs v = assign (regs k) row := by
          funext n
          by_cases eq : n = row.dst
          · subst n; simpa only [regs, assign, ite_self, ↓reduceIte, actualSource] using set
          · simpa only [regs, assign, ite_eq_right eq] using kept n eq
        have ⟨cpu, mem⟩ := ih (solo.of_tables (by unfold KernelTables; rw [tables])) restMachine rows ok.2 next endPC restFirst
        refine ⟨by simpa only [List.foldl_cons, ← update] using cpu, ?_⟩
        intro a n
        exact (mem a n).trans (by simp only [memory, tables])
    · obtain view | dead := solo.interleaving (fun _ _ => False)
        (fun i eq => (ran ⟨i,eq⟩).elim) step
      · have samePC : u.RIP = k.RIP := (congrArg (fun x : KernelState => x.RIP) view.cpu).trans rfl
        have eq : regs u = regs k := (congrArg regs view.cpu).trans rfl
        have ⟨cpu, mem⟩ := ih (view.solo solo) restMachine rows ok (samePC.trans start) endPC restFirst
        exact ⟨by simpa only [eq] using cpu, fun a n => (mem a n).trans (mem_view view a n)⟩
      · contradiction

private theorem measured_prefix {pre post : List Edge} {first e : Edge} {w}
    (inv : Invariant installed (pre ++ first :: post) e.before w) (rows : List RegisterMove)
    (finishPC : BitVec 64) (selected : Control.selected first.before)
    (outside : ¬ ChildWindow first.before.RIP.toNat)
    (phase : 0x4011b1 ≤ first.before.RIP.toNat ∧ first.before.RIP.toNat ≤ 0x4057e4)
    (entry : first.before.RIP = startPC rows finishPC) (finish : e.before.RIP = finishPC)
    (ok : consecutive rows finishPC)
    (inside : ∀ d ∈ first :: post, ∀ i, d.decision = .run i → d.before.RIP ≠ finishPC) :
    regs e.before = rows.foldl assign (regs first.before) ∧
      first.before.regValue .rsp = 0x4479d0 ∧ sameMem first.before e.before := by
  obtain ⟨_, src⟩ := inv.prefix pre.length first (by simp)
  have solo := dispatcher_solo src.endpoint selected outside
  obtain ⟨step, tail⟩ := last_segment inv.reached
  have path : DispatcherPath first.before (first :: post) e.before := .cons step (fun _ => trivial) tail
  have machine (d : Edge) (v : d ∈ first :: post) : ∃ h, Control.MachineControl h d.before := by
    obtain ⟨i,pos⟩ := List.getElem?_of_mem (List.mem_append_right pre v)
    obtain ⟨_, past⟩ := inv.prefix i d pos
    exact ⟨_, past.endpoint.refined.machine⟩
  obtain ⟨cpu, data⟩ := follow path solo machine _ _ ok entry finish inside
  have stack : first.before.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    apply src.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext selected.1 selected.2)
    left
    change 0x4011b1 ≤ first.before.RIP.toNat ∧ first.before.RIP.toNat ≤ 0x4057e4
    exact phase
  exact ⟨cpu, stack, data⟩

inductive P256Site where
  | scalar | firstPublic | decode | agreement | secondPublic

def P256Site.callPC : P256Site → BitVec 64
  | .scalar => 0x401547 | .firstPublic => 0x40191a | .decode => 0x401efb
  | .agreement => 0x402288 | .secondPublic => 0x402647

def P256Site.arity : P256Site → BitVec 64
  | .agreement => 2 | _ => 1

def P256Site.start : P256Site → BitVec 64
  | .scalar => 0x401522 | .firstPublic => 0x4018f0 | .decode => 0x401ed1
  | .agreement => 0x40225e | .secondPublic => 0x40261d

private def instructions : P256Site → List RegisterMove
  | .scalar => p256RegisterMoves.take 6
  | .firstPublic => (p256RegisterMoves.drop 6).take 6
  | .decode => (p256RegisterMoves.drop 12).take 6
  | .agreement => (p256RegisterMoves.drop 18).take 6
  | .secondPublic => p256RegisterMoves.drop 24

def P256Site.pointerOffset : P256Site → Nat
  | .scalar => 0x140 | .firstPublic => 0xd0 | .decode | .agreement => 0xf8 | .secondPublic => 0x20

def P256Site.lengthAddress : P256Site → KernelState → BitVec 64
  | .scalar, s => s.regValue .r12
  | .firstPublic, _ => 0x447b10
  | _, _ => 0x447b30

/-- The final assignments in an actual gate history up to the first execution
of the selected P-256 CALL. All six SysV argument registers have their exact
values and all PID-1 descriptor/payload bytes survive this register-only suffix. -/
theorem p256_prefix {pre post : List Edge} {first e : Edge} {w}
    (inv : Invariant installed (pre ++ first :: post) e.before w) (site : P256Site)
    (selected : Control.selected first.before) (start : first.before.RIP = site.start)
    (finish : e.before.RIP = site.callPC)
    (inside : ∀ d ∈ first :: post, ∀ i, d.decision = .run i → d.before.RIP ≠ site.callPC) :
    e.before.regValue .rdi = BitVec.ofNat 64 (0x4479d0 + site.pointerOffset) ∧
    e.before.regValue .rsi = site.arity ∧
    e.before.regValue .rdx = site.lengthAddress first.before ∧
    e.before.regValue .rcx = 0x447bb0 ∧ e.before.regValue .r8 = 73 ∧
    e.before.regValue .r9 = 0x301000 ∧
    ∀ a n, memory e.before pid1 a n = memory first.before pid1 a n := by
  obtain ⟨cpu, stack, data⟩ := measured_prefix inv (instructions site) site.callPC selected
    (by rw [start]; cases site <;> decide) (by rw [start]; cases site <;> decide)
    (by rw [start]; cases site <;> rfl) finish (by cases site <;> decide +kernel) inside
  let rs := (instructions site).foldl assign (regs first.before)
  have values : rs 7 = regs first.before 4 + BitVec.ofNat 64 site.pointerOffset ∧
      rs 6 = site.arity ∧
      rs 2 = (match site with
        | .scalar => regs first.before 12
        | .firstPublic => regs first.before 4 + 0x140
        | _ => regs first.before 4 + 0x160) ∧
      rs 1 = regs first.before 4 + 0x1e0 ∧ rs 8 = 73 ∧ rs 9 = 0x301000 := by
    cases site <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sp : regs first.before 4 = 0x4479d0 := stack
  rw [sp] at values
  obtain ⟨di, si, dx, cx, r8, r9⟩ := values
  refine ⟨(congrFun cpu 7).trans (di.trans ?_), (congrFun cpu 6).trans si,
    (congrFun cpu 2).trans (dx.trans ?_), (congrFun cpu 1).trans cx,
    (congrFun cpu 8).trans r8, (congrFun cpu 9).trans r9, data⟩
  all_goals cases site <;> rfl

inductive ExpandSite where
  | sharedSecret | key | baseNonce | exporter | request | reply

def ExpandSite.callPC : ExpandSite → BitVec 64
  | .sharedSecret => 0x4035f6 | .key => 0x4043d8 | .baseNonce => 0x40484b
  | .exporter => 0x404a15 | .request => 0x404f19 | .reply => 0x4051b9

def ExpandSite.start : ExpandSite → BitVec 64
  | .sharedSecret => 0x4035d1 | .key => 0x4043b0 | .baseNonce => 0x404826
  | .exporter => 0x4049f0 | .request => 0x404ef1 | .reply => 0x405191

private def expandCode : ExpandSite → List RegisterMove
  | .sharedSecret => expandRegisterMoves.take 6
  | .key => (expandRegisterMoves.drop 6).take 7
  | .baseNonce => (expandRegisterMoves.drop 13).take 6
  | .exporter => (expandRegisterMoves.drop 19).take 6
  | .request => (expandRegisterMoves.drop 25).take 6
  | .reply => expandRegisterMoves.drop 31

def ExpandSite.outputBytes : ExpandSite → Nat
  | .sharedSecret | .exporter => 32 | .baseNonce => 12 | _ => 16

def ExpandSite.prk : ExpandSite → Nat
  | .request | .reply => 0x447a50 | _ => 0x447aa0

def ExpandSite.slices : ExpandSite → Nat
  | .sharedSecret => 0x447b30 | _ => 0x447bb0

def ExpandSite.output : ExpandSite → Nat
  | .request | .reply => 0x447ac8 | _ => 0x4479f0

/-- All six expand sites install the observed PRK pointer, descriptor-table base,
arity, output pointer and requested length. Their full output intervals lie in BSS. -/
theorem expand_prefix {pre post : List Edge} {first e : Edge} {w ret}
    (inv : Invariant installed (pre ++ first :: post) e.before w) (site : ExpandSite)
    (selected : Control.selected first.before) (start : first.before.RIP = site.start)
    (finish : e.before.RIP = site.callPC)
    (inside : ∀ d ∈ first :: post, ∀ i, d.decision = .run i → d.before.RIP ≠ site.callPC)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = 0x20001220) :
    reg e.after .rdi = site.prk ∧ reg e.after .rsi = 32 ∧ reg e.after .rdx = site.slices ∧
    reg e.after .rcx = 5 ∧ reg e.after .r8 = site.output ∧ reg e.after .r9 = site.outputBytes ∧
    ∀ a, CryptoBridge.inRange (CryptoImage.hkdf.output e.after) a →
      CryptoBridge.inRange (0x408000, 0x14c728) a := by
  obtain ⟨cpu, stack, _⟩ := measured_prefix inv (expandCode site) site.callPC selected
    (by rw [start]; cases site <;> decide) (by rw [start]; cases site <;> decide)
    (by rw [start]; cases site <;> rfl) finish (by cases site <;> decide +kernel) inside
  let rs := (expandCode site).foldl assign (regs first.before)
  have sp : regs first.before 4 = 0x4479d0 := stack
  have vals : (rs 7).toNat = site.prk ∧ (rs 6).toNat = 32 ∧ (rs 2).toNat = site.slices ∧
      (rs 1).toNat = 5 ∧ (rs 8).toNat = site.output ∧ (rs 9).toNat = site.outputBytes := by
    cases site <;>
      (change ((regs first.before 4 + _).toNat = _) ∧ _ ∧ ((regs first.before 4 + _).toNat = _) ∧
        _ ∧ ((regs first.before 4 + _).toNat = _) ∧ _; rw [sp]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨di, si, dx, cx, out, len⟩ := vals
  have push := call_push inv.endpoint.refined.machine call
  have base : reg e.after .r8 = site.output :=
    (push.registers .r8 (by decide)).trans ((congrArg BitVec.toNat (congrFun cpu 8)).trans out)
  have count : reg e.after .r9 = site.outputBytes :=
    (push.registers .r9 (by decide)).trans ((congrArg BitVec.toNat (congrFun cpu 9)).trans len)
  refine ⟨(push.registers .rdi (by decide)).trans ((congrArg BitVec.toNat (congrFun cpu 7)).trans di),
    (push.registers .rsi (by decide)).trans ((congrArg BitVec.toNat (congrFun cpu 6)).trans si),
    (push.registers .rdx (by decide)).trans ((congrArg BitVec.toNat (congrFun cpu 2)).trans dx),
    (push.registers .rcx (by decide)).trans ((congrArg BitVec.toNat (congrFun cpu 1)).trans cx), base,count, ?_⟩
  intro a member
  change CryptoBridge.inRange (if e.after.RIP.toNat = 0x20001420 then (reg e.after .r9, 32)
    else (reg e.after .r8, reg e.after .r9)) a at member
  rw [entry, base, count] at member
  change site.output ≤ a ∧ a < site.output + site.outputBytes at member
  change 0x408000 ≤ a ∧ a < 0x408000 + 0x14c728
  cases site <;> simp [ExpandSite.output, ExpandSite.outputBytes] at member <;> omega

end ProvableZdr.Gate.Proof.CallSetup
