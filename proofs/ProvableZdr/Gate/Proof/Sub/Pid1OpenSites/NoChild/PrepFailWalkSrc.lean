import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalk

/-! # F1's walk on the source facts of one history

`failed_at_read` (`PrepFailWalk.lean`) takes `Facts`, source facts at every reachable state, which
only the history induction supplies (`PrepFlag.lean` imports it for `inv.sourceFacts`). The walk
uses those facts only at the current state and at the sources of earlier edges of its history.
This file is a copy of the walk from `stepBack` on, with `SourceFacts h s` at the current state in
place of `Facts`: `stepBack_src` hands each step back the source facts at the earlier edge
(`beforeSource`), and every lemma passes them on. The definitions it does not change (`BackOK`,
`preds`, `KeepsReg`, `postWriteAt`, `loopPCs`, ...) are used from `PrepFailWalk.lean`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open X86.UserProcess X86.Helpers
open Sub.Kept Sub.Kept.RegRows.R4011a0P06 Sub.Kept.RegRows.R4011a0P08

/-- `stepBack` with the source facts of the current state; the step sees them at the earlier edge. -/
theorem stepBack_src {h s w} {target : BitVec 64}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = target)
    (ok : BackOK target.toNat) (Q : KernelState → Prop)
    (view : ∀ {u}, SameProcessView u s → Q s → Q u)
    (step : ∀ {pre t v i u es}, pre.length < h.length → Invariant installed pre t v → SourceFacts pre t →
      Control.selected t → Solo pid1 t → t.RIP.toNat ∈ preds target.toNat →
      Engine.step P t (.run i) = .next u es → KernelTables t u ∧ (u.RIP = target → Q u → Failed pre)) :
    Q s → Failed h := by
  obtain ⟨lo,hi,saved,single,table,crypto,outside⟩ := ok
  obtain ⟨pre,e,idle,v,i,split,before,run,on,ran,_,quiet,origin⟩ :=
    lastBranch inv src.extra.transfers src.prefixMachine lo hi saved single table crypto
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have mem : e.before.RIP.toNat ∈ preds target.toNat := by
    unfold preds
    rcases origin with adj | listed
    · simp [adj]
    · simp [listed]
  have solo := dispatcher_solo before.endpoint on (outside _ mem)
  have len : pre.length < h.length := by
    rw [split, List.length_append, List.length_cons]; omega
  obtain ⟨tables,carry⟩ := step len before (beforeSource src split) on solo mem ran
  have soloA := solo.of_tables tables
  have passive : ∀ x ∈ idle, parentInstruction x = none := fun x m => (quiet x m).1
  obtain ⟨_,same,_⟩ := passive_path (last_segment (e := e) (split ▸ inv.reached)).2 soloA passive
  have nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    unfold KernelTables at tables; rw [tables]
  have rip : e.after.RIP = target := (congrArg (·.RIP) same.cpu).symm.trans pc
  intro q
  exact Failed.after_jump inv split run nsm soloA passive (carry rip (view same q))

/-- One register-keeping instruction `p` before `target`. -/
theorem carry1_src {h s w} {target : BitVec 64} (p : BitVec 64)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = target)
    (ok : BackOK target.toNat) (one : preds target.toNat = [p.toNat]) (r : Syntax.Reg) (F : BitVec 64 → Prop)
    (keeps : KeepsReg p r)
    (base : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP = p → F (s.regValue r) → Failed h) :
    F (s.regValue r) → Failed h :=
  stepBack_src inv src sel pc ok (fun t => F (t.regValue r)) (regView r F) fun _ before srcB on _ mem ran => by
    have ip := pred1 mem one
    obtain ⟨tab,kept⟩ := keeps before on ip ran
    exact ⟨tab,fun _ q => base before srcB on ip (by rw [← kept]; exact q)⟩

theorem rax_402c1e_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x402c1e) : (s.regValue .rax).msb = true → Failed h :=
  carry1_src 0x402c1b inv src sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_fast F4011a0P06.row402c1b reg402c1b .rax (by decide))
    (fun before srcB on ip => pipeCont_field before srcB (by decide) on ip)

theorem sf_402c21_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x402c21) : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).SF = true)
    (flagView (·.SF = true)) fun {pre t v i u es} _ before srcB on _ mem ran => by
      have ip : t.RIP = 0x402c1e := pred1 mem (by decide +kernel)
      obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c1e.step before.endpoint.refined.machine on ip ran
      have sf := (Launch.testFlags_self_s_z_o (u := u) (v := t.regValue .rax) eff.flags).1
      exact ⟨by unfold KernelTables; rw [ext],fun _ q => rax_402c1e_src before srcB on ip (sf.symm.trans q)⟩

theorem sf_402c36_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x402c36) : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).SF = true)
    (flagView (·.SF = true)) fun {pre t v i u es} _ before srcB on _ mem ran => by
      have ip : t.RIP = 0x402c33 := pred1 mem (by decide +kernel)
      obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c33.step before.endpoint.refined.machine on ip ran
      have sf := (Launch.testFlags_self_s_z_o (u := u) (v := t.regValue .rax) eff.flags).1
      exact ⟨by unfold KernelTables; rw [ext],
        fun _ q => pipeCont_field before srcB (by decide) on ip (sf.symm.trans q)⟩

theorem sf_402c47_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x402c47) : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).SF = true)
    (flagView (·.SF = true)) fun {pre t v i u es} _ before srcB on _ mem ran => by
      have ip : t.RIP = 0x402c44 := pred1 mem (by decide +kernel)
      obtain ⟨eff,_,ext⟩ := F4011a0P06.row402c44.step before.endpoint.refined.machine on ip ran
      have sf := (Launch.testFlags_self_s_z_o (u := u) (v := t.regValue .rax) eff.flags).1
      exact ⟨by unfold KernelTables; rw [ext],
        fun _ q => pipeCont_field before srcB (by decide) on ip (sf.symm.trans q)⟩

/-! ## The input-write arm -/

theorem rax_403382_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403382) : (s.regValue .rax).msb = true → Failed h :=
  carry1_src 0x40337e inv src sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_fast F4011a0P08.row40337e reg40337e .rax (by decide))
    (fun before srcB on ip => writeCont_field before srcB on ip)

theorem rax_403384_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403384) : (s.regValue .rax).msb = true → Failed h :=
  carry1_src 0x403382 inv src sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_jump .rax) rax_403382_src

theorem rax_403387_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403387) : (s.regValue .rax).msb = true → Failed h :=
  carry1_src 0x403384 inv src sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_fast F4011a0P08.row403384 reg403384 .rax (by decide)) rax_403384_src

theorem rax_40338a_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40338a) : (s.regValue .rax).msb = true → Failed h :=
  carry1_src 0x403387 inv src sel pc (by decide +kernel) (by decide +kernel) .rax (·.msb = true)
    (keeps_fast F4011a0P08.row403387 reg403387 .rax (by decide)) rax_403387_src

/-- At `0x40338a` the stage gives `dl = [failed]` and `failed → rax < 0`. -/
theorem dl_40338a_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40338a) : (s.regValue .rdx).extractLsb' 0 8 ≠ 0 → Failed h := by
  intro ne
  obtain ⟨f,st⟩ := postWriteAt inv src sel (by rw [pc]; decide)
  have dl := st.hdl (by rw [pc]; decide)
  have ax := st.hrax (by rw [pc]; decide)
  cases f with
  | false => exact (ne (by simpa using dl)).elim
  | true =>
    simp only [↓reduceIte] at ax
    exact rax_40338a_src inv src sel pc ax.1

theorem dl_40338d_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40338d) : (s.regValue .rdx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1_src 0x40338a inv src sel pc (by decide +kernel) (by decide +kernel) .rdx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row40338a reg40338a .rdx (by decide)) dl_40338a_src

theorem dl_403390_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403390) : (s.regValue .rdx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1_src 0x40338d inv src sel pc (by decide +kernel) (by decide +kernel) .rdx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row40338d reg40338d .rdx (by decide)) dl_40338d_src

/-- At `0x403390` the stage gives `cl = dl = [failed]`. -/
theorem cl_403390_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403390) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h := by
  intro ne
  obtain ⟨f,st⟩ := postWriteAt inv src sel (by rw [pc]; decide)
  have cl := st.hcl (by rw [pc]; decide)
  have dl := st.hdl (by rw [pc]; decide)
  cases f with
  | false => exact (ne (by simpa using cl)).elim
  | true => exact dl_403390_src inv src sel pc (by rw [dl]; decide)

/-- After `or cl,dl`. -/
theorem cl_403392_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403392) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => (t.regValue .rcx).extractLsb' 0 8 ≠ 0)
    (regView .rcx (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} _ before srcB on solo mem ran => by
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
      · exact dl_403390_src before srcB on ip (fun z => q' (by rw [c,z]; decide))
      · exact cl_403390_src before srcB on ip c

theorem cl_403394_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403394) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1_src 0x403392 inv src sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_jump .rcx) cl_403392_src

theorem cl_403397_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403397) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1_src 0x403394 inv src sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row403394 reg403394 .rcx (by decide)) cl_403394_src

theorem cl_40339a_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40339a) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1_src 0x403397 inv src sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row403397 reg403397 .rcx (by decide)) cl_403397_src

/-- The wipe entry: after the `jne` fall-through at `0x40339a` or the taken `jne` at `0x403392`. -/
theorem cl_40339c_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40339c) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => (t.regValue .rcx).extractLsb' 0 8 ≠ 0)
    (regView .rcx (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} _ before srcB on _ mem ran => by
      rcases pred2 (p := 0x40339a) (q := 0x403392) mem (by decide +kernel) with ip | ip
      · have k : KeepsReg 0x40339a .rcx := keeps_jump .rcx
        obtain ⟨tab,kept⟩ := k before on ip ran
        exact ⟨tab,fun _ q => cl_40339a_src before srcB on ip (by rw [← kept]; exact q)⟩
      · have k : KeepsReg 0x403392 .rcx := keeps_jump .rcx
        obtain ⟨tab,kept⟩ := k before on ip ran
        exact ⟨tab,fun _ q => cl_403392_src before srcB on ip (by rw [← kept]; exact q)⟩

theorem cl_40339e_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40339e) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1_src 0x40339c inv src sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row40339c reg40339c .rcx (by decide)) cl_40339c_src

/-- Inside the wipe loop `cl` is still the error byte: strong induction on the history. -/
theorem cl_loop_src : ∀ (n : Nat) {h s w}, h.length = n → Invariant installed h s w → SourceFacts h s →
    Control.selected s → s.RIP.toNat ∈ loopPCs → (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h s w len inv src sel site
    have next {p : BitVec 64} (row : FastEffectSite) {m : Nat} {assigned : List Syntax.Reg} (reg : RegSpec m assigned)
        (out : Syntax.Reg.rcx ∉ assigned) (hpc : row.pc.toNat = m) (eq : row.pc = p) (inLoop : p.toNat ∈ loopPCs)
        {target : BitVec 64} (pc : s.RIP = target) (ok : BackOK target.toNat) (one : preds target.toNat = [p.toNat]) :
        (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
      stepBack_src inv src sel pc ok (fun t => (t.regValue .rcx).extractLsb' 0 8 ≠ 0)
        (regView .rcx (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} lt before srcB on _ mem ran => by
          have ip : t.RIP = p := pred1 mem one
          obtain ⟨tab,kept⟩ := keeps_fast row reg .rcx out hpc before on (ip.trans eq.symm) ran
          exact ⟨tab,fun _ q => ih pre.length (len ▸ lt) rfl before srcB on (by rw [ip]; exact inLoop)
            (by rw [← kept]; exact q)⟩
    simp only [loopPCs,List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with p | p | p | p | p | p | p | p | p | p
    · -- 0x4033a0: after the nop 0x40339e, or the loop's `jne` 0x4033e2
      have pc : s.RIP = 0x4033a0 := BitVec.eq_of_toNat_eq p
      exact stepBack_src inv src sel pc (by decide +kernel) (fun t => (t.regValue .rcx).extractLsb' 0 8 ≠ 0)
        (regView .rcx (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} lt before srcB on _ mem ran => by
          rcases pred2 (p := 0x40339e) (q := 0x4033e2) mem (by decide +kernel) with ip | ip
          · have k : KeepsReg 0x40339e .rcx := keeps_fast F4011a0P08.row40339e reg40339e .rcx (by decide)
            obtain ⟨tab,kept⟩ := k before on ip ran
            exact ⟨tab,fun _ q => cl_40339e_src before srcB on ip (by rw [← kept]; exact q)⟩
          · have k : KeepsReg 0x4033e2 .rcx := keeps_jump .rcx
            obtain ⟨tab,kept⟩ := k before on ip ran
            exact ⟨tab,fun _ q => ih pre.length (len ▸ lt) rfl before srcB on (by rw [ip]; decide)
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

theorem cl_4033e4_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4033e4) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1_src 0x4033e2 inv src sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_jump .rcx) (fun before srcB on ip => cl_loop_src _ rfl before srcB on (by rw [ip]; decide))

theorem cl_4033e7_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4033e7) : (s.regValue .rcx).extractLsb' 0 8 ≠ 0 → Failed h :=
  carry1_src 0x4033e4 inv src sel pc (by decide +kernel) (by decide +kernel) .rcx (·.extractLsb' 0 8 ≠ 0)
    (keeps_fast F4011a0P08.row4033e4 reg4033e4 .rcx (by decide)) cl_4033e4_src

/-- After `test cl,cl`. -/
theorem zf_4033e9_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4033e9) : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).ZF = false)
    (flagView (·.ZF = false)) fun {pre t v i u es} _ before srcB on solo mem ran => by
      have ip : t.RIP = 0x4033e7 := pred1 mem (by decide +kernel)
      obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow4033e7 before.endpoint.refined.machine solo ip
        rfl (by decide +kernel) ran
      have hz := Launch.testFlags8_self_z holds.flags
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((t.regValue .rcx).extractLsb' 0 8 == 0) at hz
      refine ⟨by unfold KernelTables; rw [ext],fun _ q => cl_4033e7_src before srcB on ip ?_⟩
      intro z
      rw [hz,z] at q
      exact absurd q (by decide)

/-! ## The close fall-through -/

theorem r13_403411_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403411) : s.regValue .r13 ≠ 0 → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => t.regValue .r13 ≠ 0)
    (regView .r13 (· ≠ 0)) fun {pre t v i u es} _ before srcB on solo mem ran => by
      have ip : t.RIP = 0x40340e := pred1 mem (by decide +kernel)
      obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow40340e before.endpoint.refined.machine solo ip
        rfl (by decide +kernel) ran
      have hw : u.regValue .r13 = t.regValue .rax := holds.writes
      have zero := closeCont_rax before srcB on ip
      exact ⟨by unfold KernelTables; rw [ext],fun _ q => (q (hw.trans zero)).elim⟩

theorem r13_403415_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403415) : (s.regValue .r13).extractLsb' 0 8 ≠ 0 → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => (t.regValue .r13).extractLsb' 0 8 ≠ 0)
    (regView .r13 (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} _ before srcB on solo mem ran => by
      have ip : t.RIP = 0x403411 := pred1 mem (by decide +kernel)
      obtain ⟨holds,_,ext,_,_⟩ := Launch.prep_pure_step Launch.prepRow403411 before.endpoint.refined.machine solo ip
        rfl (by decide +kernel) ran
      have hw : u.regValue .r13 = t.regValue .r13 >>> 63 := holds.writes
      refine ⟨by unfold KernelTables; rw [ext],fun _ q => r13_403411_src before srcB on ip ?_⟩
      intro z
      rw [hw,z] at q
      exact q (by decide)

/-! ## The arrival at the clock read -/

/-- At a selected arrival at `0x4036ab` with `r13b ≠ 0`, the session records a preparation error. -/
theorem failed_at_read_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x4036ab) : (s.regValue .r13).extractLsb' 0 8 ≠ 0 → Failed h :=
  stepBack_src inv src sel pc (by decide +kernel) (fun t => (t.regValue .r13).extractLsb' 0 8 ≠ 0)
    (regView .r13 (·.extractLsb' 0 8 ≠ 0)) fun {pre t v i u es} _ before srcB on _ mem ran => by
      have m := before.endpoint.refined.machine
      have six : preds (0x4036ab : BitVec 64).toNat = [0x4036a8,0x402c21,0x402c36,0x402c47,0x4033e9,0x403415] := by
        decide +kernel
      rw [six] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with p | p | p | p | p | p
      · have ip : t.RIP = 0x4036a8 := BitVec.eq_of_toNat_eq p
        exact (Pid1Prov.noPrepXor_of_table before srcB
          (Pid1Prov.preparationHistory_of_source before srcB) ⟨_,Control.activeContext on.1 on.2,ip⟩).elim
      · have ip : t.RIP = 0x402c21 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 8 0xa84 m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        refine ⟨by unfold KernelTables; rw [ext],fun rip _ => ?_⟩
        rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
        · refine sf_402c21_src before srcB on ip ?_
          cases hs : (StatusFlags.ofRFLAGS t.RFLAGS).SF
          · simp [condHolds,hs] at taken
          · rfl
        · rw [rip] at fall; exact absurd fall (by decide)
      · have ip : t.RIP = 0x402c36 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 8 0xa6f m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        refine ⟨by unfold KernelTables; rw [ext],fun rip _ => ?_⟩
        rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
        · refine sf_402c36_src before srcB on ip ?_
          cases hs : (StatusFlags.ofRFLAGS t.RFLAGS).SF
          · simp [condHolds,hs] at taken
          · rfl
        · rw [rip] at fall; exact absurd fall (by decide)
      · have ip : t.RIP = 0x402c47 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 8 0xa5e m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        refine ⟨by unfold KernelTables; rw [ext],fun rip _ => ?_⟩
        rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
        · refine sf_402c47_src before srcB on ip ?_
          cases hs : (StatusFlags.ofRFLAGS t.RFLAGS).SF
          · simp [condHolds,hs] at taken
          · rfl
        · rw [rip] at fall; exact absurd fall (by decide)
      · have ip : t.RIP = 0x4033e9 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 5 0x2bc m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        refine ⟨by unfold KernelTables; rw [ext],fun rip _ => ?_⟩
        rcases dest with ⟨taken,_⟩ | ⟨_,fall⟩
        · refine zf_4033e9_src before srcB on ip ?_
          cases hz : (StatusFlags.ofRFLAGS t.RFLAGS).ZF
          · rfl
          · simp [condHolds,hz] at taken
        · rw [rip] at fall; exact absurd fall (by decide)
      · have ip : t.RIP = 0x403415 := BitVec.eq_of_toNat_eq p
        obtain ⟨ext,gprs,_,_,_,_⟩ := Launch.jmp32_exact_step 0x291 m on ip (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) ran
        exact ⟨by unfold KernelTables; rw [ext],
          fun _ q => r13_403415_src before srcB on ip (by rw [← regValue_of_gpr gprs .r13]; exact q)⟩

/-- F1 on the source facts: at the clock call's CONFIG read with `r13b` set, the active attempt
recorded a preparation error (`prepFlagAtRead_of` with `failed_at_read_src`). -/
theorem prepFlagAtRead_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4036ab) :
    ∀ i q, (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
      (s.regValue .r13).extractLsb' 0 8 ≠ 0 → q.setupFailed = true := by
  intro i q active atQ flag
  exact (failed_at_read_src inv src sel pc flag).flag inv active atQ

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
