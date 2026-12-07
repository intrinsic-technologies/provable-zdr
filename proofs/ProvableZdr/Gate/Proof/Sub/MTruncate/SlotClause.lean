import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotAdvance
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P09

/-! The remaining `Advances` instances: the five plain PCs that enter a clause, gate_cleanup's
guards and slot load, the conditional jumps of the clauses, the fork window with its slot store, and
the terminal tail. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup Census Census.Prov
open ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector

/-! ### Tools -/

theorem selected_of_ext {s u : KernelState} (ext : u.external = s.external) (on : Control.selected s) :
    Control.selected u := by
  unfold Control.selected; rw [ext]; exact on

theorem reg_of_gpr {s u : KernelState} (gpr : u.GPR = s.GPR) (r : Reg) : u.regValue r = s.regValue r := by
  unfold X86.State.regValue; rw [gpr]

theorem gateByte_of_ext {s u : KernelState} (ext : u.external = s.external) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  unfold Control.gateByte; rw [ext]

theorem jcc8_exec {h s i u es} {p T F : Nat} {cc : BitVec 4} {d : BitVec 8}
    (m : Control.MachineControl h s) (on : Control.selected s) (pc : s.RIP = BitVec.ofNat 64 p)
    (hp : p < 2^64) (lo : 0x400000 ≤ p) (hi : p < 0x407000)
    (checked : (JumpForm.jcc8 cc d).check (BitVec.ofNat 64 p) = true)
    (tgt : (JumpForm.jcc8 cc d).target (BitVec.ofNat 64 p) = BitVec.ofNat 64 T)
    (fall : BitVec.add (BitVec.ofNat 64 p) (BitVec.ofNat 64 (JumpForm.jcc8 cc d).length) = BitVec.ofNat 64 F)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧
      StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS ∧
      u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then BitVec.ofNat 64 T else BitVec.ofNat 64 F := by
  have toN : s.RIP.toNat = p := by rw [pc]; exact Nat.mod_eq_of_lt hp
  obtain ⟨ext, gpr, fl, rip⟩ := jcc_step (.jcc8 cc d) m on (by rw [toN]; exact lo) (by rw [toN]; exact hi)
    (by rw [pc]; exact checked) run
  have rip' : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
      then (JumpForm.jcc8 cc d).target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc8 cc d).length) := rip
  refine ⟨ext, gpr, fl, ?_⟩
  rw [rip', pc, tgt, fall]

theorem jcc32_exec {h s i u es} {p T F : Nat} {cc : BitVec 4} {d : BitVec 32}
    (m : Control.MachineControl h s) (on : Control.selected s) (pc : s.RIP = BitVec.ofNat 64 p)
    (hp : p < 2^64) (lo : 0x400000 ≤ p) (hi : p < 0x407000)
    (checked : (JumpForm.jcc32 cc d).check (BitVec.ofNat 64 p) = true)
    (tgt : (JumpForm.jcc32 cc d).target (BitVec.ofNat 64 p) = BitVec.ofNat 64 T)
    (fall : BitVec.add (BitVec.ofNat 64 p) (BitVec.ofNat 64 (JumpForm.jcc32 cc d).length) = BitVec.ofNat 64 F)
    (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.GPR = s.GPR ∧
      StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS ∧
      u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then BitVec.ofNat 64 T else BitVec.ofNat 64 F := by
  have toN : s.RIP.toNat = p := by rw [pc]; exact Nat.mod_eq_of_lt hp
  obtain ⟨ext, gpr, fl, rip⟩ := jcc_step (.jcc32 cc d) m on (by rw [toN]; exact lo) (by rw [toN]; exact hi)
    (by rw [pc]; exact checked) run
  have rip' : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
      then (JumpForm.jcc32 cc d).target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 (JumpForm.jcc32 cc d).length) := rip
  refine ⟨ext, gpr, fl, ?_⟩
  rw [rip', pc, tgt, fall]

theorem ctxPos_plainAt {head s tid} {ctx : Ctx} (n : Nat) (pc : ctx.RIP.toNat = n)
    (sp : special n = false) (lo : 0x400000 ≤ n) (hi : n < 0x407000) (mem : Mem s tid) :
    CtxPos head s tid ctx := by
  subst pc; exact ctxPos_plain (PlainPC.of_special sp lo hi) mem

/-! ### The five entries into a kill clause: `mov rdi, carrier` -/

theorem adv_seed {p q : Nat} {r : Reg}
    (spec : StepSpec (BitVec.ofNat 64 p) (.ord .keep (.fall (BitVec.ofNat 64 q))))
    (hp : p < 2^64) (hq : q < 2^64) (assign : Assigns (BitVec.ofNat 64 p) .rdi (.copy r)) (ne : r ≠ .rdi)
    (cq : carrier q = carrier p) (cr : ∀ r', carrier p = some r' → r' = r)
    (kq : killCall q = some r) (dq : rdiTid q = false) (z1 : q ≠ 0x40060e) (z0 : q ≠ 0x40061e)
    (deadQ : deadPC q = false) (tq : tailPC q = false) (fq : forkPC q = false)
    (tp : tailPC p = false) (fp : forkPC p = false) (lp : lanePC p = false) (nw : p ∉ writerNats) :
    Advances p :=
  adv_fall spec hp hq deadQ tq fq (fun _ => ⟨tp, fp, lp, nw⟩)
    (fun m on pc run F =>
      have a := assign_get (assign m on pc run) ne
      ⟨fun r' c => by
          have c' := cq.symm.trans c
          obtain rfl := cr r' c'
          exact a.1.trans (F.carry _ c'),
        some_imp kq (a.2.trans a.1.symm),
        fun e => (nomatch dq.symm.trans e),
        fun e => absurd e z1, fun e => absurd e z0⟩)

theorem adv400417 : Advances 0x400417 :=
  adv_seed F400400.step400417 (by decide) (by decide)
    (assignGate F400400.row400417 .rdi (.copy .r14) (fun _ _ _ eff => eff.writes)) (by decide)
    rfl (fun _ e => nomatch e) rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl (by decide)
theorem adv400620 : Advances 0x400620 :=
  adv_seed F4005f0.step400620 (by decide) (by decide)
    (assignGate F4005f0.row400620 .rdi (.copy .rbx) (fun _ _ _ eff => eff.writes)) (by decide)
    rfl (fun _ e => by cases e; rfl) rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl (by decide)
theorem adv40385d : Advances 0x40385d :=
  adv_seed F4011a0P09.step40385d (by decide) (by decide)
    (assignFast F4011a0P09.row40385d .rdi (.copy .r13) (fun _ _ _ eff => eff.writes)) (by decide)
    rfl (fun _ e => nomatch e) rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl (by decide)
theorem adv403999 : Advances 0x403999 :=
  adv_seed F4011a0P10.step403999 (by decide) (by decide)
    (assignFast F4011a0P10.row403999 .rdi (.copy .r15) (fun _ _ _ eff => eff.writes)) (by decide)
    rfl (fun _ e => nomatch e) rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl rfl (by decide)

/-! ### gate_cleanup: ACTIVE guard, slot load, zero test -/

theorem adv400607 : Advances 0x400607 := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have M := mem_at sp pos rfl rfl rfl
  have m := inv.endpoint.refined.machine
  obtain ⟨row,_,next,_⟩ := F4005f0.step400607 inv on pc run
  have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (memLoad s.external 0x44e001 8) 1).ZF :=
    (F4005f0.row400607.step m on pc run).1.flags.2.2.2.1
  have byte := Receive.weights_bss_word_byte m on 0x44e001 (memLoad s.external 0x44e001 8) rfl 0
    (by decide) (by decide) (by decide)
  have byte' : Control.gateByte s 0x44e001 = some (storedByte (memLoad s.external 0x44e001 8) 0) := byte
  have one : memLoad s.external 0x44e001 8 = 1 := by
    apply storedByte_injective (by decide)
    intro j hj
    obtain rfl : j = 0 := by omega
    exact (Option.some.inj (byte'.symm.trans M.1)).trans (by decide)
  rw [one] at z
  refine ⟨on', ctxPos_mem 0x40060e (pcNat next (by decide)) rfl rfl rfl (M.keep (keep (by decide)))
    ⟨none_imp rfl, none_imp rfl, fun e => absurd e (by decide), fun _ => ?_, fun e => absurd e (by decide)⟩⟩
  show (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true
  rw [z]; decide

theorem adv40060e : Advances 0x40060e := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have F := facts_at sp pos
  have M := mem_at sp pos rfl rfl rfl
  obtain ⟨ext, _, _, rip⟩ := jcc32_exec (cc := 5) (d := 0x2b5) (T := 0x4008c9) (F := 0x400614)
    inv.endpoint.refined.machine on pc (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) run
  have z : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true := F.zSet rfl
  rw [condHolds_5, z] at rip
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at rip
  exact ⟨selected_of_ext ext on, ctxPos_plainAt 0x400614 (pcNat rip (by decide)) (by decide) (by decide)
    (by decide) (M.keep (fun a _ => gateByte_of_ext ext a))⟩

theorem slot_word {h s} {tid : Tid} (m : Control.MachineControl h s) (on : Control.selected s)
    (M : Mem s tid) : memLoad s.external 0x451098 64 = tidV tid := by
  have a : (0x451098 : BitVec 64).toNat = 0x451098 := rfl
  apply storedByte_injective (by decide)
  intro j hj
  have byte := Receive.weights_bss_word_byte m on 0x451098 (memLoad s.external 0x451098 64) rfl j hj
    (by rw [a]; omega) (by rw [a]; omega)
  rw [a] at byte
  exact Option.some.inj (byte.symm.trans (M.2 j (by omega)))

theorem adv400614 : Advances 0x400614 := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have M := mem_at sp pos rfl rfl rfl
  have m := inv.endpoint.refined.machine
  obtain ⟨row,_,next,_⟩ := F4005f0.step400614 inv on pc run
  have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  have load : u.regValue .rbx = memLoad s.external 0x451098 64 := (F4005f0.row400614.step m on pc run).1.writes
  have v : (LinuxUser.Machine.ThreadContext.capture u).get .rbx = tidV tid := by
    rw [capture_get, load, slot_word m on M]
  exact ⟨on', ctxPos_mem 0x40061b (pcNat next (by decide)) rfl rfl rfl (M.keep (keep (by decide)))
    (facts_carrier rfl v rfl rfl (by decide) (by decide))⟩

theorem adv40061b : Advances 0x40061b := by
  intro h s w i u es h' tid head head' inv on pc run lo hi _ pos keep
  have sp := pcNat pc (by decide)
  have F := facts_at sp pos
  have M := mem_at sp pos rfl rfl rfl
  have m := inv.endpoint.refined.machine
  obtain ⟨row,_,next,_⟩ := F4005f0.step40061b inv on pc run
  have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  have holds := (F4005f0.row40061b.step m on pc run).1
  have zf' := holds.flags.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rbx &&& s.regValue .rbx) == 0) at zf'
  have kb : u.regValue .rbx = s.regValue .rbx := holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
  have rb : s.regValue .rbx = tidV tid := by rw [← capture_get]; exact F.carry .rbx rfl
  have nz := tidV_ne_zero lo hi
  refine ⟨on', ctxPos_mem 0x40061e (pcNat next (by decide)) rfl rfl rfl (M.keep (keep (by decide)))
    ⟨some_imp rfl (by rw [capture_get, kb, rb]), none_imp rfl, fun e => absurd e (by decide),
      fun e => absurd e (by decide), fun _ => ?_⟩⟩
  show (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
  rw [zf', BitVec.and_self, rb]
  simpa using nz

theorem adv40061e : Advances 0x40061e := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have F := facts_at sp pos
  have M := mem_at sp pos rfl rfl rfl
  obtain ⟨ext, gpr, _, rip⟩ := jcc8_exec (cc := 4) (d := 0x28) (T := 0x400648) (F := 0x400620)
    inv.endpoint.refined.machine on pc (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) run
  have z : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := F.zClear rfl
  rw [condHolds_4, z] at rip
  simp only [Bool.false_eq_true, ↓reduceIte] at rip
  exact ⟨selected_of_ext ext on, ctxPos_mem 0x400620 (pcNat rip (by decide)) rfl rfl rfl
    (M.keep (fun a _ => gateByte_of_ext ext a))
    (facts_keep (p := 0x40061e) rfl rfl rfl rfl (by decide) (by decide) (same_get (reg_of_gpr gpr .rbx)) F)⟩

/-! ### The collect lane's two conditional jumps keep R13 -/

theorem adv403868 : Advances 0x403868 := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have F := facts_at sp pos
  have M := mem_at sp pos rfl rfl rfl
  obtain ⟨ext, gpr, _, rip⟩ := jcc8_exec (cc := 4) (d := 0xa) (T := 0x403874) (F := 0x40386a)
    inv.endpoint.refined.machine on pc (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) run
  have M' := M.keep (fun a _ => gateByte_of_ext ext a)
  have r13 := same_get (s := s) (u := u) (reg_of_gpr gpr .r13)
  refine ⟨selected_of_ext ext on, ?_⟩
  split at rip
  · exact ctxPos_mem 0x403874 (pcNat rip (by decide)) rfl rfl rfl M'
      (facts_keep (p := 0x403868) rfl rfl rfl rfl (by decide) (by decide) r13 F)
  · exact ctxPos_mem 0x40386a (pcNat rip (by decide)) rfl rfl rfl M'
      (facts_keep (p := 0x403868) rfl rfl rfl rfl (by decide) (by decide) r13 F)

theorem adv40386e : Advances 0x40386e := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have F := facts_at sp pos
  have M := mem_at sp pos rfl rfl rfl
  obtain ⟨ext, gpr, _, rip⟩ := jcc32_exec (cc := 5) (d := 0x1f5f) (T := 0x4057d3) (F := 0x403874)
    inv.endpoint.refined.machine on pc (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) run
  have M' := M.keep (fun a _ => gateByte_of_ext ext a)
  have r13 := same_get (s := s) (u := u) (reg_of_gpr gpr .r13)
  refine ⟨selected_of_ext ext on, ?_⟩
  split at rip
  · exact ctxPos_plainAt 0x4057d3 (pcNat rip (by decide)) (by decide) (by decide) (by decide) M'
  · exact ctxPos_mem 0x403874 (pcNat rip (by decide)) rfl rfl rfl M'
      (facts_keep (p := 0x40386e) rfl rfl rfl rfl (by decide) (by decide) r13 F)

/-! ### The fork window -/

theorem adv4037aa : Advances 0x4037aa := by
  intro h s w i u es h' tid head head' inv on pc run lo hi _ pos keep
  have sp := pcNat pc (by decide)
  have W := win_at sp pos rfl rfl
  have m := inv.endpoint.refined.machine
  obtain ⟨row,_,next,_⟩ := F4011a0P09.step4037aa inv on pc run
  have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  have holds := (F4011a0P09.row4037aa.step m on pc run).1
  have sf' := holds.flags.2.2.2.2.1
  have zf' := holds.flags.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb at sf'
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rax &&& s.regValue .rax) == 0) at zf'
  simp only [BitVec.and_self] at sf' zf'
  have ra : s.regValue .rax = tidV tid := by rw [← capture_get]; exact W.rax
  have ka : u.regValue .rax = s.regValue .rax := holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have kb : u.regValue .rbx = s.regValue .rbx := holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
  refine ⟨on', ctxPos_fork 0x4037ad (pcNat next (by decide)) rfl rfl rfl
    ⟨?_, ?_, (keep (by decide) _ (.inl rfl)).trans W.active, fun e => absurd e (by decide),
      fun _ => ⟨?_, ?_⟩, fun e => absurd e (by decide)⟩
    (facts_none rfl rfl rfl (by decide) (by decide))⟩
  · rw [capture_get, ka, ra]
  · rw [capture_get, kb, ← capture_get]; exact W.rbx
  · show (StatusFlags.ofRFLAGS u.RFLAGS).SF = false
    rw [sf', ra]; exact tidV_msb hi
  · show (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
    rw [zf', ra]; simpa using tidV_ne_zero lo hi

theorem adv4037ad : Advances 0x4037ad := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have W := win_at sp pos rfl rfl
  obtain ⟨ext, gpr, fl, rip⟩ := jcc32_exec (cc := 8) (d := 0x2ae) (T := 0x403a61) (F := 0x4037b3)
    inv.endpoint.refined.machine on pc (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) run
  have t := W.tested rfl
  have sF : (StatusFlags.ofRFLAGS s.RFLAGS).SF = false := t.1
  have zF : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := t.2
  rw [condHolds_8, sF] at rip
  simp only [Bool.false_eq_true, ↓reduceIte] at rip
  refine ⟨selected_of_ext ext on, ctxPos_fork 0x4037b3 (pcNat rip (by decide)) rfl rfl rfl
    ⟨?_, ?_, (gateByte_of_ext ext _).trans W.active, fun e => absurd e (by decide),
      fun e => absurd e (by decide), fun _ => ?_⟩
    (facts_none rfl rfl rfl (by decide) (by decide))⟩
  · rw [same_get (reg_of_gpr gpr .rax)]; exact W.rax
  · rw [same_get (reg_of_gpr gpr .rbx)]; exact W.rbx
  · show (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false
    rw [fl]; exact zF

theorem adv4037b3 : Advances 0x4037b3 := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have W := win_at sp pos rfl rfl
  obtain ⟨ext, gpr, _, rip⟩ := jcc32_exec (cc := 4) (d := 0xc8b) (T := 0x404444) (F := 0x4037b9)
    inv.endpoint.refined.machine on pc (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) run
  have zF : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := W.signed rfl
  rw [condHolds_4, zF] at rip
  simp only [Bool.false_eq_true, ↓reduceIte] at rip
  refine ⟨selected_of_ext ext on, ctxPos_fork 0x4037b9 (pcNat rip (by decide)) rfl rfl rfl
    ⟨?_, ?_, (gateByte_of_ext ext _).trans W.active, fun e => absurd e (by decide),
      fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    (facts_none rfl rfl rfl (by decide) (by decide))⟩
  · rw [same_get (reg_of_gpr gpr .rax)]; exact W.rax
  · rw [same_get (reg_of_gpr gpr .rbx)]; exact W.rbx

theorem adv4037b9 : Advances 0x4037b9 := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc (by decide)
  have W := win_at sp pos rfl rfl
  have m := inv.endpoint.refined.machine
  obtain ⟨row,_,next,_⟩ := F4011a0P09.step4037b9 inv on pc run
  have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  have holds := (F4011a0P09.row4037b9.step m on pc run).1
  have ka : u.regValue .rax = s.regValue .rax := holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have kb : u.regValue .rbx = s.regValue .rbx := holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl
  refine ⟨on', ctxPos_fork 0x4037bc (pcNat next (by decide)) rfl rfl rfl
    ⟨?_, ?_, (keep (by decide) _ (.inl rfl)).trans W.active, fun e => absurd e (by decide),
      fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
    (facts_none rfl rfl rfl (by decide) (by decide))⟩
  · rw [same_get ka]; exact W.rax
  · rw [same_get kb]; exact W.rbx

theorem slot_toNat {j : Nat} (hj : j < 8) :
    ((0x44e040 : BitVec 64) + 0x3058 + BitVec.ofNat 64 j).toNat = 0x451098 + j := by
  rw [show (0x44e040 : BitVec 64) + 0x3058 = 0x451098 from by decide, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have a : (0x451098 : BitVec 64).toNat = 0x451098 := rfl
  rw [a, Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

/-- The fork store writes the child into the slot and leaves ACTIVE alone. -/
theorem adv4037bc : Advances 0x4037bc := by
  intro h s w i u es h' tid head head' inv on pc run _ _ mu pos keep
  have sp := pcNat pc (by decide)
  have W := win_at sp pos rfl rfl
  have m := inv.endpoint.refined.machine
  obtain ⟨row,_,next,_⟩ := F4011a0P09.step4037bc inv on pc run
  have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  have wr : memLoad u.external (s.regValue .rbx + 0x3058) 64 = s.regValue .rax :=
    (F4011a0P09.row4037bc.step m on pc run).1.writes
  have ra : s.regValue .rax = tidV tid := by rw [← capture_get]; exact W.rax
  have rb : s.regValue .rbx = 0x44e040 := by rw [← capture_get]; exact W.rbx
  rw [ra, rb, show (0x44e040 : BitVec 64) + 0x3058 = 0x451098 from by decide] at wr
  have act := (WriteCensus.W4011a0P09.write4037bc inv on (by rw [pc]; rfl) run).1 0x44e001 (by
    rintro ⟨j, hj, eq⟩
    have rb3 : WriteCensus.gpr64 s 3 = 0x44e040 := rb
    rw [rb3, slot_toNat hj] at eq
    omega)
  have a : (0x451098 : BitVec 64).toNat = 0x451098 := rfl
  refine ⟨on', ctxPos_plainAt 0x4037c3 (pcNat next (by decide)) (by decide) (by decide) (by decide)
    ⟨act.trans W.active, fun j hj => ?_⟩⟩
  have byte := Receive.weights_bss_word_byte mu on' 0x451098 (tidV tid) wr j (by omega)
    (by rw [a]; omega) (by rw [a]; omega)
  rw [a] at byte
  exact byte

/-! ### The terminal tail -/

theorem adv4000a7 : Advances 0x4000a7 := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  obtain ⟨row,_,_,_,_,next⟩ := SpecialRows.step4000a7 inv on pc run
  refine ⟨⟨row.current.trans on.1, row.task ▸ on.2⟩, ?_⟩
  rcases next with e | e
  · exact ctxPos_tail 0x4000a7 (pcNat (e.trans pc) (by decide)) rfl rfl
      (facts_none rfl rfl rfl (by decide) (by decide))
  · exact ctxPos_tail 0x4000a9 (pcNat e (by decide)) rfl rfl (facts_none rfl rfl rfl (by decide) (by decide))

theorem adv4000a9 : Advances 0x4000a9 := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  obtain ⟨row,_,next,_⟩ := F400083.step4000a9 inv on pc run
  exact ⟨⟨row.current.trans on.1, row.task ▸ on.2⟩,
    ctxPos_tail 0x4000ae (pcNat next (by decide)) rfl rfl (facts_none rfl rfl rfl (by decide) (by decide))⟩

theorem adv4000b0 : Advances 0x4000b0 := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  obtain ⟨row,_,_,_,_,_,next⟩ := F400083.step4000b0 inv on pc run
  refine ⟨⟨row.current.trans on.1, row.task ▸ on.2⟩, ?_⟩
  rcases next with e | ⟨_, e, _⟩
  · exact ctxPos_tail 0x4000a9 (pcNat e (by decide)) rfl rfl (facts_none rfl rfl rfl (by decide) (by decide))
  · exact nomatch e

end ProvableZdr.Gate.Proof.Sub.MTruncate
