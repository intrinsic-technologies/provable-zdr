import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailRet
import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseGuard
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4011a0P06
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4011a0P08
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepBody

/-! # F1, part 2: from the preparation failure arms back to the replies

`failed_at_read`: at a selected arrival at the clock read `0x4036ab` with the error byte
`r13b` set, the session records a preparation error (`Failed h`).

The proof walks backward one PID-1 instruction at a time (`stepBack`, via `lastBranch`). Each
instruction keeps the kernel tables, and the passive edges after it are silent, so `Failed` before
the instruction gives `Failed` now (`Failed.after_jump`). The walks:
* the three `pipe2` `js` arms `0x402c21/0x402c36/0x402c47`: SF of the `test rax,rax` before is
  the result's sign, and a negative `pipe2` result means `Failed` (`pipeCont_field`);
* the write arm `0x4033e9`: ZF of `test cl,cl` is `cl == 0`. `cl` is the error byte from
  `0x403390` on (through the zero-wipe loop, by strong induction on the history). At `0x403390`
  the stage (`PostWriteState`) gives `cl = dl`, and at `0x40338a` it gives `dl ≠ 0 → rax < 0`.
  `rax` is the write result from the CALL continuation `0x40337e` on (`writeCont_field`);
* the close fall-through `0x403415`: `r13 = rax >>> 63` with `rax = 0` (`closeCont_rax`), so
  `r13b = 0`, against the hypothesis;
* `0x4036a8` never runs before `0x4036ab` (`Pid1Prov.noPrepXor_of_table`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open X86.UserProcess X86.Helpers
open Sub.Kept Sub.Kept.RegRows.R4011a0P06 Sub.Kept.RegRows.R4011a0P08

/-- The main proof's source facts at every reachable state (the premise of the whole walk). -/
abbrev Facts : Prop := ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → SourceFacts h s

/-! ## One step back -/

/-- The gate destinations `lastBranch` applies to, whose predecessors are outside the child window. -/
def BackOK (n : Nat) : Prop := 0x400000 < n ∧ n < 0x407000 ∧ savedContinuation n = false ∧
  n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧ (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n) ∧
  ∀ p ∈ (previousStart n).toList ++ gateDirectSources n, ¬ ChildWindow p

instance (n : Nat) : Decidable (BackOK n) := by unfold BackOK; infer_instance

/-- The possible last PID-1 instructions before `n`. -/
def preds (n : Nat) : List Nat := (previousStart n).toList ++ gateDirectSources n

theorem pred1 {t p : BitVec 64} {n : Nat} (mem : t.toNat ∈ preds n) (eq : preds n = [p.toNat]) : t = p := by
  rw [eq, List.mem_singleton] at mem; exact BitVec.eq_of_toNat_eq mem

theorem pred2 {t p q : BitVec 64} {n : Nat} (mem : t.toNat ∈ preds n) (eq : preds n = [p.toNat, q.toNat]) :
    t = p ∨ t = q := by
  rw [eq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with m | m
  · exact .inl (BitVec.eq_of_toNat_eq m)
  · exact .inr (BitVec.eq_of_toNat_eq m)

/-- A predicate of PID 1's CPU that implies `Failed` before its last instruction implies it now. -/
theorem stepBack {h s w} {target : BitVec 64} (facts : Facts)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = target)
    (ok : BackOK target.toNat) (Q : KernelState → Prop)
    (view : ∀ {u}, SameProcessView u s → Q s → Q u)
    (step : ∀ {pre t v i u es}, pre.length < h.length → Invariant installed pre t v → Control.selected t →
      Solo pid1 t → t.RIP.toNat ∈ preds target.toNat → Engine.step P t (.run i) = .next u es →
      KernelTables t u ∧ (u.RIP = target → Q u → Failed pre)) :
    Q s → Failed h := by
  obtain ⟨lo,hi,saved,single,table,crypto,outside⟩ := ok
  obtain ⟨pre,e,idle,v,i,split,before,run,on,ran,_,quiet,origin⟩ :=
    lastBranch inv (facts inv).extra.transfers (facts inv).prefixMachine lo hi saved single table crypto
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have mem : e.before.RIP.toNat ∈ preds target.toNat := by
    unfold preds
    rcases origin with adj | listed
    · simp [adj]
    · simp [listed]
  have solo := dispatcher_solo before.endpoint on (outside _ mem)
  have len : pre.length < h.length := by
    rw [split, List.length_append, List.length_cons]; omega
  obtain ⟨tables,carry⟩ := step len before on solo mem ran
  have soloA := solo.of_tables tables
  have passive : ∀ x ∈ idle, parentInstruction x = none := fun x m => (quiet x m).1
  obtain ⟨_,same,_⟩ := passive_path (last_segment (e := e) (split ▸ inv.reached)).2 soloA passive
  have nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    unfold KernelTables at tables; rw [tables]
  have rip : e.after.RIP = target := (congrArg (·.RIP) same.cpu).symm.trans pc
  intro q
  exact Failed.after_jump inv split run nsm soloA passive (carry rip (view same q))

theorem regView (r : Syntax.Reg) (F : BitVec 64 → Prop) {u s : KernelState} (same : SameProcessView u s)
    (q : F (s.regValue r)) : F (u.regValue r) := by
  rwa [Receive.register_view same] at q

theorem flagView (F : StatusFlags → Prop) {u s : KernelState} (same : SameProcessView u s)
    (q : F (StatusFlags.ofRFLAGS s.RFLAGS)) : F (StatusFlags.ofRFLAGS u.RFLAGS) := by
  have eq : u.RFLAGS = s.RFLAGS := (congrArg (·.RFLAGS) same.cpu).symm
  rw [eq]; exact q

/-- PID 1's instruction at `n` keeps the kernel tables and the register `r`. -/
def KeepsReg (n : BitVec 64) (r : Syntax.Reg) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = n →
    Engine.step P s (.run i) = .next u es → KernelTables s u ∧ u.regValue r = s.regValue r

theorem keeps_fast (row : FastEffectSite) {n : Nat} {assigned : List Syntax.Reg} (reg : RegSpec n assigned)
    (r : Syntax.Reg) (out : r ∉ assigned) (hpc : row.pc.toNat = n := by decide) : KeepsReg row.pc r := by
  intro h s w i u es inv sel atPC run
  obtain ⟨_,_,ext⟩ := row.step inv.endpoint.refined.machine sel atPC run
  exact ⟨by unfold KernelTables; rw [ext], reg inv sel ((congrArg BitVec.toNat atPC).trans hpc) run r out⟩

theorem keeps_jump {n : BitVec 64} (r : Syntax.Reg) (hjump : (jumpAt n.toNat).isSome = true := by decide +kernel)
    (lo : 0x400000 ≤ n.toNat := by decide) (hi : n.toNat < 0x407000 := by decide) : KeepsReg n r := by
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp hjump
  intro h s w i u es inv sel atPC run
  have hlo : 0x400000 ≤ s.RIP.toNat := atPC ▸ lo
  have hhi : s.RIP.toNat < 0x407000 := atPC ▸ hi
  obtain ⟨ext,gpr,_⟩ := JumpForm.step f inv.endpoint.refined.machine sel hlo hhi
    (jump_checked hlo hhi (atPC ▸ hf)) run
  exact ⟨by unfold KernelTables; rw [ext], regValue_of_gpr gpr r⟩

/-- One register-keeping instruction `p` before `target`. -/
theorem carry1 {h s w} {target : BitVec 64} (p : BitVec 64) (facts : Facts)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = target)
    (ok : BackOK target.toNat) (one : preds target.toNat = [p.toNat]) (r : Syntax.Reg) (F : BitVec 64 → Prop)
    (keeps : KeepsReg p r)
    (base : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = p → F (s.regValue r) → Failed h) :
    F (s.regValue r) → Failed h :=
  stepBack facts inv sel pc ok (fun t => F (t.regValue r)) (regView r F) fun _ before on _ mem ran => by
    have ip := pred1 mem one
    obtain ⟨tab,kept⟩ := keeps before on ip ran
    exact ⟨tab,fun _ q => base before on ip (by rw [← kept]; exact q)⟩

/-! ## The write stage at `0x40338a` and `0x403390` (pattern of `Pid1Prov/PrepSites.lean`) -/

def pwSites : List Nat := [0x40338a, 0x403390]

inductive PWSite (h : List Edge) (s : KernelState) : Prop where
  | other (out : s.RIP.toNat ∉ pwSites)
  | post (failed : Bool) (st : Launch.PostWriteState failed h s)

theorem pwOutsideList {pc : BitVec 64} {pcs : List (BitVec 64)} (mem : pc ∈ pcs)
    (disjoint : ∀ n ∈ pcs.map BitVec.toNat, n ∉ pwSites) : pc.toNat ∉ pwSites :=
  disjoint _ (List.mem_map_of_mem mem)

/-- Copy of the private `notSelected` (`Pid1Prov/PrepSites.lean`). -/
theorem pwNotSelected {s : KernelState} (on : Control.selected s) (c : KernelData.PendingSyscall s.external pid1) :
    False := by
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have user := on.2
  rw [task] at user
  simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user

theorem pwBeyond {pc : BitVec 64} (lo : 0x4066d0 ≤ pc.toNat) : pc.toNat ∉ pwSites := by
  intro mem
  have hi := (by decide +kernel : ∀ n ∈ pwSites, n < 0x4066d0) _ mem
  omega

/-- Copy of the private `memsetOff` (`Pid1Prov/PrepSites.lean`). -/
theorem pwMemsetOff {s : KernelState} {dst count} (m : Launch.MemsetStage dst count s) : s.RIP.toNat ∉ pwSites := by
  apply pwBeyond
  cases m <;> first | (rename_i ip; rw [ip]; decide) | (first | assumption | simp_all)

local macro "pw_off " member:term : tactic =>
  `(tactic| exact .other (pwOutsideList $member (by decide +kernel)))

set_option maxRecDepth 8192 in
theorem pwStage {h s} (on : Control.selected s) (prep : Launch.PrepStage h s) : PWSite h s := by
  cases prep with
  | pipes p =>
    cases p with
    | prePipe1 _ _ pcs _ _ _ _ _ _ _ => pw_off pcs
    | inMemset1 _ _ st _ _ _ _ _ | inMemset2 _ _ st _ _ _ _ _ => exact .other (pwMemsetOff st)
    | inPipe2Pre _ _ _ st _ _ => pw_off st.pc
    | inPipe2Pending _ _ pend _ => obtain ⟨c,_⟩ := pend.call; exact (pwNotSelected on c).elim
    | inPipe2Ret _ _ _ pc _ _ _ _ _ => exact .other (by rw [pc]; decide +kernel)
    | postPipe which _ _ _ _ _ body => cases which <;> pw_off body.1
  | format f => cases f with | f1 st => pw_off st.inPCs | f2 st => pw_off st.inPCs
  | writeSetup st => pw_off st.inPCs
  | inWritePre _ _ ex => obtain ⟨_,_,_,_,_,_,_,st,_⟩ := ex; pw_off st.pc
  | inWritePending _ ex => obtain ⟨_,_,_,_,pend⟩ := ex; obtain ⟨c,_⟩ := pend.call; exact (pwNotSelected on c).elim
  | inWriteRet _ _ _ pc _ _ _ _ _ _ => exact .other (by rw [pc]; decide +kernel)
  | postWrite failed st => exact .post failed st
  | wipeClose _ st => pw_off st.inPCs
  | inClosePre _ _ ex => obtain ⟨_,_,_,_,_,st,_⟩ := ex; pw_off st.pc
  | inClosePending _ ex => obtain ⟨_,_,_,pend⟩ := ex; obtain ⟨c,_⟩ := pend.call; exact (pwNotSelected on c).elim
  | inCloseRet _ _ pc _ _ _ => exact .other (by rw [pc]; decide +kernel)
  | toClock st => pw_off st.inPCs

set_option maxRecDepth 8192 in
theorem pwPrep {h s} (on : Control.selected s) (prep : Launch.PrepInv h s) : PWSite h s := by
  have ctx := Control.activeContext on.1 on.2
  cases prep with
  | withChild _ _ _ none =>
    exact .other (fun m => none _ ctx ((by decide +kernel : ∀ n ∈ pwSites, n ∈ Launch.bodyTrackedPCs) _ m))
  | outside _ _ none =>
    exact .other (fun m => none _ ctx ((by decide +kernel : ∀ n ∈ pwSites, n ∈ Launch.allTrackedPCs) _ m))
  | inRbxPre _ _ _ st => exact .other ((by decide +kernel : ∀ n ∈ Launch.rbxPrePCs, n ∉ pwSites) _ st.1)
  | inRbxBody _ st => exact .other ((by decide +kernel : ∀ n ∈ Launch.rbxBodyPCs, n ∉ pwSites) _ st.inPCs)
  | inPrep st => exact pwStage on st
  | atClockEntry _ _ pc _ => exact .other (by rw [pc]; decide +kernel)

theorem postWriteAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (site : s.RIP.toNat ∈ pwSites) : ∃ f, Launch.PostWriteState f h s := by
  cases pwPrep on (Pid1Prov.prepInv_of_source inv src) with
  | other out => exact (out site).elim
  | post f st => exact ⟨f,st⟩

/-! ## The `pipe2` arms -/

theorem rax_402c1e (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402c1e) : (s.regValue .rax).msb = true → Failed h :=
  carry1 0x402c1b facts inv sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_fast F4011a0P06.row402c1b reg402c1b .rax (by decide))
    (fun before on ip => pipeCont_field before (facts before) (by decide) on ip)

theorem sf_402c21 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402c21) : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).SF = true)
    (flagView (·.SF = true)) fun {pre t v i u es} _ before on _ mem ran => by
      have ip : t.RIP = 0x402c1e := pred1 mem (by decide +kernel)
      obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c1e.step before.endpoint.refined.machine on ip ran
      have sf := (Launch.testFlags_self_s_z_o (u := u) (v := t.regValue .rax) eff.flags).1
      exact ⟨by unfold KernelTables; rw [ext],fun _ q => rax_402c1e facts before on ip (sf.symm.trans q)⟩

theorem sf_402c36 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402c36) : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).SF = true)
    (flagView (·.SF = true)) fun {pre t v i u es} _ before on _ mem ran => by
      have ip : t.RIP = 0x402c33 := pred1 mem (by decide +kernel)
      obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c33.step before.endpoint.refined.machine on ip ran
      have sf := (Launch.testFlags_self_s_z_o (u := u) (v := t.regValue .rax) eff.flags).1
      exact ⟨by unfold KernelTables; rw [ext],
        fun _ q => pipeCont_field before (facts before) (by decide) on ip (sf.symm.trans q)⟩

theorem sf_402c47 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402c47) : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).SF = true)
    (flagView (·.SF = true)) fun {pre t v i u es} _ before on _ mem ran => by
      have ip : t.RIP = 0x402c44 := pred1 mem (by decide +kernel)
      obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c44.step before.endpoint.refined.machine on ip ran
      have sf := (Launch.testFlags_self_s_z_o (u := u) (v := t.regValue .rax) eff.flags).1
      exact ⟨by unfold KernelTables; rw [ext],
        fun _ q => pipeCont_field before (facts before) (by decide) on ip (sf.symm.trans q)⟩

/-! ## The input-write arm -/

theorem rax_403382 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403382) : (s.regValue .rax).msb = true → Failed h :=
  carry1 0x40337e facts inv sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_fast F4011a0P08.row40337e reg40337e .rax (by decide))
    (fun before on ip => writeCont_field before (facts before) on ip)

theorem rax_403384 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403384) : (s.regValue .rax).msb = true → Failed h :=
  carry1 0x403382 facts inv sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_jump .rax) (rax_403382 facts)

theorem rax_403387 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403387) : (s.regValue .rax).msb = true → Failed h :=
  carry1 0x403384 facts inv sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_fast F4011a0P08.row403384 reg403384 .rax (by decide)) (rax_403384 facts)

theorem rax_40338a (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40338a) : (s.regValue .rax).msb = true → Failed h :=
  carry1 0x403387 facts inv sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_fast F4011a0P08.row403387 reg403387 .rax (by decide)) (rax_403387 facts)

/-- At `0x40338a` the stage gives `dl = [failed]` and `failed → rax < 0`. -/
theorem dl_40338a (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40338a) : (s.regValue .rdx).extractLsb' 0 8 ≠ 0 → Failed h := by
  intro ne
  obtain ⟨f,st⟩ := postWriteAt inv (facts inv) sel (by rw [pc]; decide)
  have dl := st.hdl (by rw [pc]; decide)
  have ax := st.hrax (by rw [pc]; decide)
  cases f with
  | false => exact (ne (by simpa using dl)).elim
  | true =>
    simp only [↓reduceIte] at ax
    exact rax_40338a facts inv sel pc ax.1

theorem dl_40338d (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40338d) : (s.regValue .rdx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1 0x40338a facts inv sel pc (by decide +kernel) (by decide +kernel) .rdx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row40338a reg40338a .rdx (by decide)) (dl_40338a facts)

theorem dl_403390 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403390) : (s.regValue .rdx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1 0x40338d facts inv sel pc (by decide +kernel) (by decide +kernel) .rdx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row40338d reg40338d .rdx (by decide)) (dl_40338d facts)

/-- At `0x403390` the stage gives `cl = dl = [failed]`. -/
theorem cl_403390 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403390) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h := by
  intro ne
  obtain ⟨f,st⟩ := postWriteAt inv (facts inv) sel (by rw [pc]; decide)
  have cl := st.hcl (by rw [pc]; decide)
  have dl := st.hdl (by rw [pc]; decide)
  cases f with
  | false => exact (ne (by simpa using cl)).elim
  | true => exact dl_403390 facts inv sel pc (by rw [dl]; decide)

/-- After `or cl,dl`. -/
theorem cl_403392 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403392) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => (t.regValue .rcx).extractLsb' 0 8 ≠ 0)
    (regView .rcx (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} _ before on solo mem ran => by
      have ip : t.RIP = 0x403390 := pred1 mem (by decide +kernel)
      obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow403390 before.endpoint.refined.machine solo ip
        rfl (by decide +kernel) ran
      have hw : u.regValue .rcx = mergeGPR 8
          (((Operand.reg 1 : Operand 8).read (attemptState t i.bits)) |||
           ((Operand.reg 2 : Operand 8).read (attemptState t i.bits))) (t.regValue .rcx) := holds.writes
      refine ⟨by unfold KernelTables; rw [ext],fun _ q => ?_⟩
      rw [hw,Launch.mergeGPR8_extract] at q
      have q' : (t.regValue .rcx).extractLsb' 0 8 ||| (t.regValue .rdx).extractLsb' 0 8 ≠ 0 := q
      by_cases c : (t.regValue .rcx).extractLsb' 0 8 = 0
      · exact dl_403390 facts before on ip (fun z => q' (by rw [c,z]; decide))
      · exact cl_403390 facts before on ip c

theorem cl_403394 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403394) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1 0x403392 facts inv sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_jump .rcx) (cl_403392 facts)

theorem cl_403397 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403397) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1 0x403394 facts inv sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row403394 reg403394 .rcx (by decide)) (cl_403394 facts)

theorem cl_40339a (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40339a) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1 0x403397 facts inv sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row403397 reg403397 .rcx (by decide)) (cl_403397 facts)

/-- The wipe entry: after the `jne` fall-through at `0x40339a` or the taken `jne` at `0x403392`. -/
theorem cl_40339c (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40339c) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => (t.regValue .rcx).extractLsb' 0 8 ≠ 0)
    (regView .rcx (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} _ before on _ mem ran => by
      rcases pred2 (p := 0x40339a) (q := 0x403392) mem (by decide +kernel) with ip | ip
      · have k : KeepsReg 0x40339a .rcx := keeps_jump .rcx
        obtain ⟨tab,kept⟩ := k before on ip ran
        exact ⟨tab,fun _ q => cl_40339a facts before on ip (by rw [← kept]; exact q)⟩
      · have k : KeepsReg 0x403392 .rcx := keeps_jump .rcx
        obtain ⟨tab,kept⟩ := k before on ip ran
        exact ⟨tab,fun _ q => cl_403392 facts before on ip (by rw [← kept]; exact q)⟩

theorem cl_40339e (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40339e) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1 0x40339c facts inv sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row40339c reg40339c .rcx (by decide)) (cl_40339c facts)

/-- The zero-wipe loop `0x4033a0..0x4033e2`. -/
def loopPCs : List Nat :=
  [0x4033a0,0x4033a8,0x4033b0,0x4033b8,0x4033c0,0x4033c8,0x4033d0,0x4033d8,0x4033dc,0x4033e2]

/-- Inside the wipe loop `cl` is still the error byte: strong induction on the history. -/
theorem cl_loop (facts : Facts) : ∀ (n : Nat) {h s w}, h.length = n → Invariant installed h s w →
    Control.selected s → s.RIP.toNat ∈ loopPCs → (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h s w len inv sel site
    have next {p : BitVec 64} (row : FastEffectSite) {m : Nat} {assigned : List Syntax.Reg} (reg : RegSpec m assigned)
        (out : Syntax.Reg.rcx ∉ assigned) (hpc : row.pc.toNat = m) (eq : row.pc = p) (inLoop : p.toNat ∈ loopPCs)
        {target : BitVec 64} (pc : s.RIP = target) (ok : BackOK target.toNat) (one : preds target.toNat = [p.toNat]) :
        (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
      stepBack facts inv sel pc ok (fun t => (t.regValue .rcx).extractLsb' 0 8 ≠ 0)
        (regView .rcx (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} lt before on _ mem ran => by
          have ip : t.RIP = p := pred1 mem one
          obtain ⟨tab,kept⟩ := keeps_fast row reg .rcx out hpc before on (ip.trans eq.symm) ran
          exact ⟨tab,fun _ q => ih pre.length (len ▸ lt) rfl before on (by rw [ip]; exact inLoop)
            (by rw [← kept]; exact q)⟩
    simp only [loopPCs,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with p | p | p | p | p | p | p | p | p | p
    · -- 0x4033a0: after the nop 0x40339e, or the loop's `jne` 0x4033e2
      have pc : s.RIP = 0x4033a0 := BitVec.eq_of_toNat_eq p
      exact stepBack facts inv sel pc (by decide +kernel) (fun t => (t.regValue .rcx).extractLsb' 0 8 ≠ 0)
        (regView .rcx (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} lt before on _ mem ran => by
          rcases pred2 (p := 0x40339e) (q := 0x4033e2) mem (by decide +kernel) with ip | ip
          · have k : KeepsReg 0x40339e .rcx := keeps_fast F4011a0P08.row40339e reg40339e .rcx (by decide)
            obtain ⟨tab,kept⟩ := k before on ip ran
            exact ⟨tab,fun _ q => cl_40339e facts before on ip (by rw [← kept]; exact q)⟩
          · have k : KeepsReg 0x4033e2 .rcx := keeps_jump .rcx
            obtain ⟨tab,kept⟩ := k before on ip ran
            exact ⟨tab,fun _ q => ih pre.length (len ▸ lt) rfl before on (by rw [ip]; decide)
              (by rw [← kept]; exact q)⟩
    · exact next F4011a0P08.row4033a0 reg4033a0 (by decide) (by decide) (p := 0x4033a0) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033a8) (by decide +kernel) (by decide +kernel)
    · exact next F4011a0P08.row4033a8 reg4033a8 (by decide) (by decide) (p := 0x4033a8) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033b0) (by decide +kernel) (by decide +kernel)
    · exact next F4011a0P08.row4033b0 reg4033b0 (by decide) (by decide) (p := 0x4033b0) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033b8) (by decide +kernel) (by decide +kernel)
    · exact next F4011a0P08.row4033b8 reg4033b8 (by decide) (by decide) (p := 0x4033b8) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033c0) (by decide +kernel) (by decide +kernel)
    · exact next F4011a0P08.row4033c0 reg4033c0 (by decide) (by decide) (p := 0x4033c0) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033c8) (by decide +kernel) (by decide +kernel)
    · exact next F4011a0P08.row4033c8 reg4033c8 (by decide) (by decide) (p := 0x4033c8) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033d0) (by decide +kernel) (by decide +kernel)
    · exact next F4011a0P08.row4033d0 reg4033d0 (by decide) (by decide) (p := 0x4033d0) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033d8) (by decide +kernel) (by decide +kernel)
    · exact next F4011a0P08.row4033d8 reg4033d8 (by decide) (by decide) (p := 0x4033d8) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033dc) (by decide +kernel) (by decide +kernel)
    · exact next F4011a0P08.row4033dc reg4033dc (by decide) (by decide) (p := 0x4033dc) (by decide) (by decide)
        (BitVec.eq_of_toNat_eq p : s.RIP = 0x4033e2) (by decide +kernel) (by decide +kernel)

theorem cl_4033e4 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4033e4) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1 0x4033e2 facts inv sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_jump .rcx) (fun before on ip => cl_loop facts _ rfl before on (by rw [ip]; decide))

theorem cl_4033e7 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4033e7) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1 0x4033e4 facts inv sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row4033e4 reg4033e4 .rcx (by decide)) (cl_4033e4 facts)

/-- After `test cl,cl`. -/
theorem zf_4033e9 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4033e9) : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).ZF = false)
    (flagView (·.ZF = false)) fun {pre t v i u es} _ before on solo mem ran => by
      have ip : t.RIP = 0x4033e7 := pred1 mem (by decide +kernel)
      obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow4033e7 before.endpoint.refined.machine solo ip
        rfl (by decide +kernel) ran
      have hz := Launch.testFlags8_self_z holds.flags
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((t.regValue .rcx).extractLsb' 0 8 == 0) at hz
      refine ⟨by unfold KernelTables; rw [ext],fun _ q => cl_4033e7 facts before on ip ?_⟩
      intro z
      rw [hz,z] at q
      exact absurd q (by decide)

/-! ## The close fall-through -/

theorem r13_403411 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403411) : s.regValue .r13 ≠ 0 → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => t.regValue .r13 ≠ 0)
    (regView .r13 (· ≠ 0)) fun {pre t v i u es} _ before on solo mem ran => by
      have ip : t.RIP = 0x40340e := pred1 mem (by decide +kernel)
      obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow40340e before.endpoint.refined.machine solo ip
        rfl (by decide +kernel) ran
      have hw : u.regValue .r13 = t.regValue .rax := holds.writes
      have zero := closeCont_rax before (facts before) on ip
      exact ⟨by unfold KernelTables; rw [ext],fun _ q => (q (hw.trans zero)).elim⟩

theorem r13_403415 (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x403415) : (s.regValue .r13).extractLsb' 0 8 ≠ 0 → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => (t.regValue .r13).extractLsb' 0 8 ≠ 0)
    (regView .r13 (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} _ before on solo mem ran => by
      have ip : t.RIP = 0x403411 := pred1 mem (by decide +kernel)
      obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow403411 before.endpoint.refined.machine solo ip
        rfl (by decide +kernel) ran
      have hw : u.regValue .r13 = t.regValue .r13 >>> 63 := holds.writes
      refine ⟨by unfold KernelTables; rw [ext],fun _ q => r13_403411 facts before on ip ?_⟩
      intro z
      rw [hw,z] at q
      exact q (by decide)

/-! ## The arrival at the clock read -/

/-- At a selected arrival at `0x4036ab` with `r13b ≠ 0`, the session records a preparation error. -/
theorem failed_at_read (facts : Facts) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4036ab) : (s.regValue .r13).extractLsb' 0 8 ≠ 0 → Failed h :=
  stepBack facts inv sel pc (by decide +kernel) (fun t => (t.regValue .r13).extractLsb' 0 8 ≠ 0)
    (regView .r13 (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} _ before on _ mem ran => by
      have m := before.endpoint.refined.machine
      have six : preds (0x4036ab : BitVec 64).toNat = [0x4036a8,0x402c21,0x402c36,0x402c47,0x4033e9,0x403415] := by
        decide +kernel
      rw [six] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with p | p | p | p | p | p
      · have ip : t.RIP = 0x4036a8 := BitVec.eq_of_toNat_eq p
        exact (Pid1Prov.noPrepXor_of_table before (facts before)
          (Pid1Prov.preparationHistory_of_source before (facts before)) ⟨_,Control.activeContext on.1 on.2,ip⟩).elim
      · have ip : t.RIP = 0x402c21 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 8 0xa84 m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        refine ⟨by unfold KernelTables; rw [ext],fun rip _ => ?_⟩
        rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
        · refine sf_402c21 facts before on ip ?_
          cases hs : (StatusFlags.ofRFLAGS t.RFLAGS).SF
          · simp [condHolds,hs] at taken
          · rfl
        · rw [rip] at fall; exact absurd fall (by decide)
      · have ip : t.RIP = 0x402c36 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 8 0xa6f m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        refine ⟨by unfold KernelTables; rw [ext],fun rip _ => ?_⟩
        rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
        · refine sf_402c36 facts before on ip ?_
          cases hs : (StatusFlags.ofRFLAGS t.RFLAGS).SF
          · simp [condHolds,hs] at taken
          · rfl
        · rw [rip] at fall; exact absurd fall (by decide)
      · have ip : t.RIP = 0x402c47 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 8 0xa5e m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        refine ⟨by unfold KernelTables; rw [ext],fun rip _ => ?_⟩
        rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
        · refine sf_402c47 facts before on ip ?_
          cases hs : (StatusFlags.ofRFLAGS t.RFLAGS).SF
          · simp [condHolds,hs] at taken
          · rfl
        · rw [rip] at fall; exact absurd fall (by decide)
      · have ip : t.RIP = 0x4033e9 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 5 0x2bc m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        refine ⟨by unfold KernelTables; rw [ext],fun rip _ => ?_⟩
        rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
        · refine zf_4033e9 facts before on ip ?_
          cases hz : (StatusFlags.ofRFLAGS t.RFLAGS).ZF
          · rfl
          · simp [condHolds,hz] at taken
        · rw [rip] at fall; exact absurd fall (by decide)
      · have ip : t.RIP = 0x403415 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,gprs,_,_,_,_⟩ := Launch.jmp32_exact_step 0x291 m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        exact ⟨by unfold KernelTables; rw [ext],
          fun _ q => r13_403415 facts before on ip (by rw [← regValue_of_gpr gprs .r13]; exact q)⟩

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
