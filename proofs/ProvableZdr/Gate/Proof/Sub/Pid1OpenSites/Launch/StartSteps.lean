import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartBack
import ProvableZdr.Gate.Census.Rows.F400980P1

/-! # Steps of the REQ/END walk after the AES call

One lemma per region of `Region` (`Launch/StartBack.lean`) for a step of PID 1, then `region_run`
for any region and `region_view` for a step of the environment. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge Census WriteCensus
open Receive

local instance instStartStepsBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

theorem pb_fail {x : BitVec 64} (h : x ∈ failPCs) : x ∈ phaseBackPCs := by
  simp only [phaseBackPCs, List.mem_append]; simp [h]
theorem pb_ok {x : BitVec 64} (h : x ∈ okPCs) : x ∈ phaseBackPCs := by
  simp only [phaseBackPCs, List.mem_append]; simp [h]
theorem pb_slice {x : BitVec 64} (h : x ∈ slicePCs) : x ∈ phaseBackPCs := by
  simp only [phaseBackPCs, List.mem_append]; simp [h]
theorem pb_epi {x : BitVec 64} (h : x ∈ epiPCs) : x ∈ phaseBackPCs := by
  simp only [phaseBackPCs, List.mem_append]; simp [h]

set_option maxRecDepth 16384 in
theorem mid_in_back_nat :
    (midPCs.map BitVec.toNat).all (fun n => (backPCs.map BitVec.toNat).contains n) = true := by
  decide +kernel

theorem back_of_mid {x : BitVec 64} (h : x ∈ midPCs) : x ∈ backPCs :=
  mem_of_nat_contains (all_nat mid_in_back_nat h)

/-! ### `gate_phase` after the call -/

set_option maxHeartbeats 1000000 in
theorem phase_run (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {g : Ghost} {base h s w i u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (pc : s.RIP ∈ phaseBackPCs) {f_phase f_rec : CallFrame}
    (stk : callStack h = f_phase :: f_rec :: base) (phCont : f_phase.continuation = 0x400025)
    (recCont : f_rec.continuation = 0x400ea2) (d : PhaseData g s) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have keepStk : stackChange ⟨s, .run i, u, es⟩ = .keep →
      callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base :=
    fun keep => by rw [callStack_snoc, keep]; exact stk
  rcases List.mem_append.mp pc with pc1 | hep
  rcases List.mem_append.mp pc1 with pc2 | hsl
  rcases List.mem_append.mp pc2 with pc3 | hok
  rcases List.mem_append.mp pc3 with h2 | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h5b | h5d
    · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step (pc := 0x40125b) (next := 0x40125d)
        (by decide) m sel h5b step
      obtain ⟨eff, _⟩ := F4011a0P00.row40125b.step m sel h5b step
      have zf : (flags u).ZF =
          ((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32 == 0) := eff.flags.2.2.2.1
      have same := no_writes ok_noWrites inv sel (rip_mem h5b (by decide +kernel)) step
      obtain ⟨sl, gd⟩ := d.1 h5b
      refine ⟨selU, .phase (rip_mem ripU (by decide +kernel)) f_phase f_rec
        (keepStk (stackChange_of_keepPC (by rw [h5b]; decide +kernel))) phCont recCont
        (PhaseData.at5d ripU (sl.step fun a _ _ => same a) fun k2 z => gd k2 ?_)⟩
      change (flags u).ZF = true at z
      rw [zf] at z
      show (s.regValue .rax).setWidth 32 = 0
      simpa using z
    · obtain ⟨ext, _, _, keep, _, dest⟩ := ProvableZdr.Gate.Proof.Launch.jcc32_exact_step 4 0x00001e7d m sel h5d
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
      have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
      have same := no_writes ok_noWrites inv sel (rip_mem h5d (by decide +kernel)) step
      obtain ⟨sl, gd⟩ := d.2.1 h5d
      have slU : Slot g u := sl.step fun a _ _ => same a
      rcases dest with ⟨taken, ripU⟩ | ⟨_, ripU⟩
      · have ip : u.RIP = 0x4030e0 := ripU.trans (by decide)
        exact ⟨selU, .phase (rip_mem ip (by decide +kernel)) f_phase f_rec (keepStk keep) phCont recCont
          (PhaseData.ok (rip_mem ip (by decide +kernel)) slU fun k2 => gd k2 taken)⟩
      · have ip : u.RIP = 0x401263 := ripU.trans (by decide)
        exact ⟨selU, .phase (rip_mem ip (by decide +kernel)) f_phase f_rec (keepStk keep) phCont recCont
          (PhaseData.none (.inl (rip_mem ip (by decide +kernel))))⟩
  · -- the failed-open arm
    by_cases hdd : s.RIP = 0x4057dd
    · obtain ⟨selU, ripU⟩ := ReqEndRows.step4057dd m sel hdd step
      obtain ⟨holds, _⟩ := ReqEndRows.row4057dd.step m sel hdd step
      have hw : u.regValue .rax = (0xffffffff : BitVec 32).signExtend 64 := holds.writes
      have keep : stackChange ⟨s, .run i, u, es⟩ = .keep := stackChange_of_keepPC (by rw [hdd]; decide +kernel)
      exact ⟨selU, .phase (rip_mem ripU (by decide +kernel)) f_phase f_rec (keepStk keep) phCont recCont
        (PhaseData.epi (rip_mem ripU (by decide +kernel)) (.inl (by rw [hw]; decide)))⟩
    · obtain ⟨selU, inT, keep⟩ := table_step fail_table m sel hf (by simpa using hdd) step notStop
      exact ⟨selU, .phase (pb_fail inT) f_phase f_rec (keepStk keep) phCont recCont (PhaseData.none (.inl inT))⟩
  · -- the accepted-open arm
    obtain ⟨selU, inT, keep⟩ := table_step ok_table m sel hok (by simp) step notStop
    have same := no_writes ok_noWrites inv sel (List.mem_append_left _ (List.mem_append_left _ hok)) step
    obtain ⟨sl, gd⟩ := d.2.2.1 hok
    have slU : Slot g u := sl.step fun a _ _ => same a
    rcases List.mem_append.mp inT with inT' | hf'
    · rcases List.mem_append.mp inT' with hok' | he4
      · exact ⟨selU, .phase (pb_ok hok') f_phase f_rec (keepStk keep) phCont recCont (PhaseData.ok hok' slU gd)⟩
      · have ip : u.RIP = 0x4057e4 := by simpa using he4
        exact ⟨selU, .phase (rip_mem ip (by decide +kernel)) f_phase f_rec (keepStk keep) phCont recCont
          (PhaseData.epi (rip_mem ip (by decide +kernel)) (.inr ⟨slU, gd⟩))⟩
    · exact ⟨selU, .phase (pb_fail hf') f_phase f_rec (keepStk keep) phCont recCont (PhaseData.none (.inl hf'))⟩
  · -- the slice-length panic
    by_cases h720 : s.RIP = 0x405720
    · obtain ⟨_, _, selU, ripU, _, _, _⟩ := direct_call_exec (dest := 0x405e40) m sel
        (by rw [h720]; decide +kernel) (by rw [h720]; decide +kernel) step
      exact ⟨selU, .panic (rip_mem ripU (by decide +kernel))⟩
    · obtain ⟨selU, inT, keep⟩ := table_step slice_table m sel hsl (by simpa using h720) step notStop
      exact ⟨selU, .phase (pb_slice inT) f_phase f_rec (keepStk keep) phCont recCont (PhaseData.none (.inr inT))⟩
  · -- the epilogue
    have raxU : u.regValue .rax = s.regValue .rax := regs_kept epi_rax inv sel hep step (by simp)
    have same := no_writes ok_noWrites inv sel (List.mem_append_left _ (List.mem_append_right _ hep)) step
    have dU : (u.regValue .rax).msb = true ∨ (Slot g u ∧ g.Good) := by
      rcases d.2.2.2 hep with neg | ⟨sl, gd⟩
      · exact .inl (by rw [raxU]; exact neg)
      · exact .inr ⟨sl.step fun a _ _ => same a, gd⟩
    by_cases h7f5 : s.RIP = 0x4057f5
    · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
        rw [h7f5]; decide +kernel
      obtain ⟨f', tail', head', top'⟩ := retAligned inv sel (by rw [h7f5]; decide) (by rw [h7f5]; decide) opC3
      obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
      have saved := liveFrames inv f_phase (stk ▸ List.mem_cons_self)
      obtain ⟨_, pop, ripU, _, ext⟩ :=
        gate_ret_execution m sel (by rw [h7f5]; decide) (by rw [h7f5]; decide) opC3 step
      have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
      have eq25 : u.RIP = 0x400025 := ripU.trans ((saved.stackTop_eq sel top').trans phCont)
      have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_rec :: base := by
        rw [callStack_snoc, pop]; simp [adjustStack, stk]
      exact ⟨selU, .record (rip_mem eq25 (by decide +kernel)) f_rec stkU recCont (BackData.at25 (.inl eq25) dU)⟩
    · obtain ⟨selU, inT, keep⟩ := table_step epi_table m sel hep (by simpa using h7f5) step notStop
      exact ⟨selU, .phase (pb_epi inT) f_phase f_rec (keepStk keep) phCont recCont (PhaseData.epi inT dU)⟩

/-! ### `record_phase` after `gate_phase` returns -/

set_option maxHeartbeats 1000000 in
theorem record_run (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {g : Ghost} {base h s w i u es} (parts : Sub.Kept.Parts h s) (inv : Invariant installed h s w)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (pc : s.RIP ∈ backPCs) {f_rec : CallFrame}
    (stk : callStack h = f_rec :: base) (recCont : f_rec.continuation = 0x400ea2) (d : BackData g s) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have keepStk : stackChange ⟨s, .run i, u, es⟩ = .keep →
      callStack (h ++ [⟨s, .run i, u, es⟩]) = f_rec :: base :=
    fun keep => by rw [callStack_snoc, keep]; exact stk
  by_cases h25 : s.RIP = 0x400025
  · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step (pc := 0x400025) (next := 0x400028)
      (by decide) m sel h25 step
    have raxU := regs_kept (regs := [.rax]) (pcs := [0x400025]) (by decide +kernel) inv sel (by simp [h25])
      step (r := .rax) (by simp)
    have same := no_writes ok_noWrites inv sel (rip_mem h25 (by decide +kernel)) step
    have dU : (u.regValue .rax).msb = true ∨ (Slot g u ∧ g.Good) := by
      rcases d.1 (.inl h25) with neg | ⟨sl, gd⟩
      · exact .inl (by rw [raxU]; exact neg)
      · exact .inr ⟨sl.step fun a _ _ => same a, gd⟩
    exact ⟨selU, .record (rip_mem ripU (by decide +kernel)) f_rec
      (keepStk (stackChange_of_keepPC (by rw [h25]; decide +kernel))) recCont (BackData.at25 (.inr ripU) dU)⟩
  by_cases h28 : s.RIP = 0x400028
  · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step (pc := 0x400028) (next := 0x40002a)
      (by decide) m sel h28 step
    obtain ⟨eff, _⟩ := F400014.row400028.step m sel h28 step
    have r12U : u.regValue .r12 = memLoad s.external (stackPtr s) 64 := eff.writes.1
    have raxU := regs_kept (regs := [.rax]) (pcs := [0x400028]) (by decide +kernel) inv sel (by simp [h28])
      step (r := .rax) (by simp)
    have sp := rsp_at parts sel h28
      (by decide +kernel : Sub.Pid1Stack.rspRange 0x400028 = some (0x44bf90, 0x44bf90))
    have spEq : stackPtr s = 0x44bf90 := BitVec.toNat_inj.mp (by rw [sp]; rfl)
    have dU : (u.regValue .rax).msb = true ∨ (u.regValue .r12 = g.r0 ∧ g.Good) := by
      rcases d.1 (.inr h28) with neg | ⟨sl, gd⟩
      · exact .inl (by rw [raxU]; exact neg)
      · refine .inr ⟨?_, gd⟩
        rw [r12U, spEq]
        exact memLoad_of_gateBytes m sel (by decide) (by decide) (by decide) (fun k hk => sl k hk)
    exact ⟨selU, .record (rip_mem ripU (by decide +kernel)) f_rec
      (keepStk (stackChange_of_keepPC (by rw [h28]; decide +kernel))) recCont (BackData.at2a (.inl ripU) dU)⟩
  by_cases h2a : s.RIP = 0x40002a
  · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step (pc := 0x40002a) (next := 0x40002d)
      (by decide) m sel h2a step
    obtain ⟨eff, _⟩ := F400014.row40002a.step m sel h2a step
    have r11U : u.regValue .r11 = s.regValue .rax := eff.writes
    have r12U := regs_kept (regs := [.r12]) (pcs := [0x40002a]) (by decide +kernel) inv sel (by simp [h2a])
      step (r := .r12) (by simp)
    have dU : (u.regValue .r11).msb = true ∨ (u.regValue .r12 = g.r0 ∧ g.Good) := by
      rw [r11U, r12U]; exact d.2.1 (.inl h2a)
    exact ⟨selU, .record (rip_mem ripU (by decide +kernel)) f_rec
      (keepStk (stackChange_of_keepPC (by rw [h2a]; decide +kernel))) recCont
      (BackData.mid (rip_mem ripU (by decide +kernel)) dU)⟩
  by_cases h46 : s.RIP = 0x400046
  · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
      rw [h46]; decide +kernel
    obtain ⟨f', tail', head', top'⟩ := retAligned inv sel (by rw [h46]; decide) (by rw [h46]; decide) opC3
    obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
    have saved := liveFrames inv f_rec (stk ▸ List.mem_cons_self)
    obtain ⟨_, pop, ripU, _, ext⟩ := gate_ret_execution m sel (by rw [h46]; decide) (by rw [h46]; decide) opC3 step
    have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
    have eqEa2 : u.RIP = 0x400ea2 := ripU.trans ((saved.stackTop_eq sel top').trans recCont)
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = base := by
      rw [callStack_snoc, pop]; simp [adjustStack, stk]
    have raxU := regs_kept (regs := [.rax, .r12]) (pcs := [0x400046]) (by decide +kernel) inv sel
      (by simp [h46]) step (r := .rax) (by simp)
    have r12U := regs_kept (regs := [.rax, .r12]) (pcs := [0x400046]) (by decide +kernel) inv sel
      (by simp [h46]) step (r := .r12) (by simp)
    have dU : (u.regValue .rax).msb = true ∨ (u.regValue .r12 = g.r0 ∧ g.Good) := by
      rw [raxU, r12U]; exact d.2.1 (.inr h46)
    exact ⟨selU, .tail (rip_mem eqEa2 (by decide +kernel)) stkU
      (TailData.at eqEa2 (fun _ => dU) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)))⟩
  by_cases h43 : s.RIP = 0x400043
  · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step (pc := 0x400043) (next := 0x400046)
      (by decide) m sel h43 step
    obtain ⟨eff, _⟩ := F400014.row400043.step m sel h43 step
    have raxU : u.regValue .rax = s.regValue .r11 := eff.writes
    have r12U := regs_kept mid_r11 inv sel (rip_mem h43 (by decide +kernel)) step (r := .r12) (by simp)
    have dU : (u.regValue .rax).msb = true ∨ (u.regValue .r12 = g.r0 ∧ g.Good) := by
      rw [raxU, r12U]; exact d.2.2 (rip_mem h43 (by decide +kernel))
    exact ⟨selU, .record (rip_mem ripU (by decide +kernel)) f_rec
      (keepStk (stackChange_of_keepPC (by rw [h43]; decide +kernel))) recCont (BackData.at2a (.inr ripU) dU)⟩
  have inMid : s.RIP ∈ midPCs := by
    simp only [backPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
    rcases pc with e | e | e | e | e | e | e | e | e | e
    all_goals first | exact absurd e ‹_› | exact rip_mem e (by decide +kernel)
  have mem : s.RIP ∈ midPCs ++ wipePCs := List.mem_append_left _ inMid
  have r11U := regs_kept mid_r11 inv sel mem step (r := .r11) (by simp)
  have r12U := regs_kept mid_r11 inv sel mem step (r := .r12) (by simp)
  have dM : (u.regValue .r11).msb = true ∨ (u.regValue .r12 = g.r0 ∧ g.Good) := by
    rw [r11U, r12U]; exact d.2.2 inMid
  by_cases h3b : s.RIP = 0x40003b
  · obtain ⟨selU, ripU⟩ := record_stosq_step m sel h3b step
    have keep : stackChange ⟨s, .run i, u, es⟩ = .keep := stackChange_of_keepPC (by rw [h3b]; decide +kernel)
    rcases ripU with e | e
    · exact ⟨selU, .record (rip_mem e (by decide +kernel)) f_rec (keepStk keep) recCont
        (BackData.mid (rip_mem e (by decide +kernel)) dM)⟩
    · exact ⟨selU, .record (rip_mem e (by decide +kernel)) f_rec (keepStk keep) recCont
        (BackData.mid (rip_mem e (by decide +kernel)) dM)⟩
  by_cases h3e : s.RIP = 0x40003e
  · obtain ⟨_, _, selU, ripU, _, _, stkU⟩ := direct_call_exec (dest := 0x400047) m sel
      (by rw [h3e]; decide +kernel) (by rw [h3e]; decide +kernel) step
    have contEq : (⟨⟨s, .run i, u, []⟩, 5⟩ : CallFrame).continuation = 0x400043 := by
      unfold CallFrame.continuation; dsimp only; rw [h3e]; decide
    exact ⟨selU, .wipe (rip_mem ripU (by decide +kernel)) _ f_rec (stk ▸ stkU) contEq recCont dM⟩
  have notSpec : s.RIP ∉ ([0x40003b, 0x40003e, 0x400043] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h3b, h3e, h43⟩
  obtain ⟨selU, inT, keep⟩ := table_step mid_table m sel inMid notSpec step notStop
  exact ⟨selU, .record (back_of_mid inT) f_rec (keepStk keep) recCont (BackData.mid inT dM)⟩

/-! ### `wipe_images` -/

set_option maxHeartbeats 1000000 in
theorem wipe_run (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {g : Ghost} {base h s w i u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (pc : s.RIP ∈ wipePCs) {f_wipe f_rec : CallFrame}
    (stk : callStack h = f_wipe :: f_rec :: base) (wipeCont : f_wipe.continuation = 0x400043)
    (recCont : f_rec.continuation = 0x400ea2) (d : WipeData g s) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have mem : s.RIP ∈ midPCs ++ wipePCs := List.mem_append_right _ pc
  have r11U := regs_kept mid_r11 inv sel mem step (r := .r11) (by simp)
  have r12U := regs_kept mid_r11 inv sel mem step (r := .r12) (by simp)
  have dU : WipeData g u := by unfold WipeData at d ⊢; rw [r11U, r12U]; exact d
  have keepStk : stackChange ⟨s, .run i, u, es⟩ = .keep →
      callStack (h ++ [⟨s, .run i, u, es⟩]) = f_wipe :: f_rec :: base :=
    fun keep => by rw [callStack_snoc, keep]; exact stk
  by_cases h5a : s.RIP = 0x40005a
  · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .p256 (by decide) h5a step
    have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
    have keep : stackChange ⟨s, .run i, u, es⟩ = .keep := stackChange_of_keepPC (by rw [h5a]; decide +kernel)
    rcases ripU with eqSame | eqNext
    · exact ⟨selU, .wipe (by rw [eqSame, h5a]; decide) f_wipe f_rec (keepStk keep) wipeCont recCont dU⟩
    · exact ⟨selU, .wipe (by rw [eqNext, h5a]; decide) f_wipe f_rec (keepStk keep) wipeCont recCont dU⟩
  by_cases h6d : s.RIP = 0x40006d
  · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .hkdf (by decide) h6d step
    have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
    have keep : stackChange ⟨s, .run i, u, es⟩ = .keep := stackChange_of_keepPC (by rw [h6d]; decide +kernel)
    rcases ripU with eqSame | eqNext
    · exact ⟨selU, .wipe (by rw [eqSame, h6d]; decide) f_wipe f_rec (keepStk keep) wipeCont recCont dU⟩
    · exact ⟨selU, .wipe (by rw [eqNext, h6d]; decide) f_wipe f_rec (keepStk keep) wipeCont recCont dU⟩
  by_cases h80 : s.RIP = 0x400080
  · obtain ⟨ripU, _, ext, _, _⟩ := image_wipe_run m sel .aes (by decide) h80 step
    have selU := selected_of_tables sel (by unfold KernelTables; rw [ext])
    have keep : stackChange ⟨s, .run i, u, es⟩ = .keep := stackChange_of_keepPC (by rw [h80]; decide +kernel)
    rcases ripU with eqSame | eqNext
    · exact ⟨selU, .wipe (by rw [eqSame, h80]; decide) f_wipe f_rec (keepStk keep) wipeCont recCont dU⟩
    · exact ⟨selU, .wipe (by rw [eqNext, h80]; decide) f_wipe f_rec (keepStk keep) wipeCont recCont dU⟩
  by_cases h82 : s.RIP = 0x400082
  · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
      rw [h82]; decide +kernel
    obtain ⟨f', tail', head', top'⟩ := retAligned inv sel (by rw [h82]; decide) (by rw [h82]; decide) opC3
    obtain ⟨rfl, rfl⟩ := List.cons.inj (stk.symm.trans head')
    have saved := liveFrames inv f_wipe (stk ▸ List.mem_cons_self)
    obtain ⟨_, pop, ripU, _, ext⟩ := gate_ret_execution m sel (by rw [h82]; decide) (by rw [h82]; decide) opC3 step
    have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
    have eq43 : u.RIP = 0x400043 := ripU.trans ((saved.stackTop_eq sel top').trans wipeCont)
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_rec :: base := by
      rw [callStack_snoc, pop]; simp [adjustStack, stk]
    exact ⟨selU, .record (rip_mem eq43 (by decide +kernel)) f_rec stkU recCont
      (BackData.mid (rip_mem eq43 (by decide +kernel)) dU)⟩
  have notSpec : s.RIP ∉ ([0x40005a, 0x40006d, 0x400080, 0x400082] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h5a, h6d, h80, h82⟩
  obtain ⟨selU, inT, keep⟩ := table_step wipe_table m sel pc notSpec step notStop
  exact ⟨selU, .wipe inT f_wipe f_rec (keepStk keep) wipeCont recCont dU⟩

/-! ### `gate_main` after `record_phase` returns -/

set_option maxHeartbeats 1000000 in
theorem tail_run {g : Ghost} {base h s w i u es} (wf : Wf g) (inv : Invariant installed h s w)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (pc : s.RIP ∈ tailPCs) (stk : callStack h = base) (d : TailData g s) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have keepStk : stackChange ⟨s, .run i, u, es⟩ = .keep → callStack (h ++ [⟨s, .run i, u, es⟩]) = base :=
    fun keep => by rw [callStack_snoc, keep]; exact stk
  simp only [tailPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with ha2 | ha5 | hab | haf
  · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step (pc := 0x400ea2) (next := 0x400ea5)
      (by decide) m sel ha2 step
    obtain ⟨eff, _⟩ := F400980P1.row400ea2.step m sel ha2 step
    have sf : (flags u).SF = (s.regValue .rax &&& s.regValue .rax).msb := eff.flags.2.2.2.2.1
    have r12U := regs_kept (regs := [.r12]) (pcs := [0x400ea2]) (by decide +kernel) inv sel (by simp [ha2])
      step (r := .r12) (by simp)
    have da := d.1 ha2
    refine ⟨selU, .tail (rip_mem ripU (by decide +kernel))
      (keepStk (stackChange_of_keepPC (by rw [ha2]; decide +kernel)))
      (TailData.at ripU (fun h => absurd h (by decide)) (fun _ c8 => ?_) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)))⟩
    change (flags u).SF = false at c8
    rw [sf, BitVec.and_self] at c8
    rcases da with neg | ok
    · rw [neg] at c8; cases c8
    · rw [r12U]; exact ok
  · obtain ⟨ext, _, _, keep, _, dest⟩ := ProvableZdr.Gate.Proof.Launch.jcc32_exact_step 8 0x0000015a m sel ha5
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
    have r12U := regs_kept (regs := [.r12]) (pcs := [0x400ea5]) (by decide +kernel) inv sel (by simp [ha5])
      step (r := .r12) (by simp)
    rcases dest with ⟨_, ripU⟩ | ⟨fall, ripU⟩
    · exact ⟨selU, .other (rip_mem (x := 0x401005) (ripU.trans (by decide)) (by decide +kernel)) (keepStk keep)⟩
    · have ip : u.RIP = 0x400eab := ripU.trans (by decide)
      have ok := d.2.1 ha5 fall
      exact ⟨selU, .tail (rip_mem ip (by decide +kernel)) (keepStk keep)
        (TailData.at ip (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun _ => by rw [r12U]; exact ok) (fun h => absurd h (by decide)))⟩
  · obtain ⟨selU, ripU⟩ := ReqEndRows.reqEnd_straight_step (pc := 0x400eab) (next := 0x400eaf)
      (by decide) m sel hab step
    obtain ⟨eff, _⟩ := F400980P1.row400eab.step m sel hab step
    have zf : (flags u).ZF =
        (cmpSpec ((s.regValue .r12).setWidth 32) (BitVec.signExtend 32 (6 : BitVec 8))).ZF :=
      eff.flags.2.2.2.1
    obtain ⟨r12, gd⟩ := d.2.2.1 hab
    refine ⟨selU, .tail (rip_mem ripU (by decide +kernel))
      (keepStk (stackChange_of_keepPC (by rw [hab]; decide +kernel)))
      (TailData.at ripU (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) (fun _ c4 => ?_))⟩
    change (flags u).ZF = false at c4
    rw [zf, cmp_zf, r12] at c4
    have k2 : g.K2 := by
      rcases wf.kind with k | k
      · exact k
      · exfalso
        have k' : g.r0.setWidth 32 = 6 := k
        rw [k'] at c4
        exact absurd c4 (by decide)
    exact ⟨k2, gd k2⟩
  · obtain ⟨ext, _, _, keep, _, dest⟩ := ProvableZdr.Gate.Proof.Launch.jcc32_exact_step 4 0xfffffaf1 m sel haf
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
    rcases dest with ⟨_, ripU⟩ | ⟨_, ripU⟩
    · exact ⟨selU, .other (rip_mem (x := 0x4009a6) (ripU.trans (by decide)) (by decide +kernel)) (keepStk keep)⟩
    · exact absurd notStop (enterSite_some_at_stop selU (.inr (.inl (ripU.trans (by decide)))))

/-! ### `gate_main`'s END return and failure exit, `gate_start`, the panic path -/

set_option maxHeartbeats 1000000 in
theorem other_run (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (machine : Receive.ReachedMachineInv)
    {g : Ghost} {base h s w i u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (pc : s.RIP ∈ otherPCs) (stk : callStack h = base) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases h9b4 : s.RIP = 0x4009b4
  · have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by
      rw [h9b4]; decide +kernel
    obtain ⟨fM, older, headM, topM⟩ := retAligned inv sel (by rw [h9b4]; decide) (by rw [h9b4]; decide) opC3
    have contM := gate_main_ret_frame onlyStart replyFrame resumeFrame liveFrames retAligned machine
      inv sel h9b4 headM
    have savedM := liveFrames inv fM (headM ▸ List.mem_cons_self)
    obtain ⟨ripU, _, ext⟩ := gate_ret_step m sel (by rw [h9b4]; decide) (by rw [h9b4]; decide) opC3 step
    have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
    exact ⟨selU, .startExit (ripU.trans ((savedM.stackTop_eq sel topM).trans contM))⟩
  · obtain ⟨selU, inT, keep⟩ := table_step other_table m sel pc (by simpa using h9b4) step notStop
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = base := by rw [callStack_snoc, keep]; exact stk
    exact ⟨selU, .other inT stkU⟩

theorem exit_run {g : Ghost} {base h s w i u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (pc : s.RIP = 0x40000f) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨selU, _, _, dest⟩ :=
    reqEnd_jump_step (pc := 0x40000f) (f := .jmp32 0x0000006f) (by simp [reqEndJumps])
      inv.endpoint.refined.machine sel pc step
  rcases dest with eqT | ⟨hc, _⟩
  · exact (enterSite_some_at_stop selU (.inl eqT) notStop).elim
  · cases hc

set_option maxHeartbeats 400000 in
theorem panic_run {g : Ghost} {base h s w i u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (sel : Control.selected s) (pc : s.RIP ∈ panicPCs) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases he44 : s.RIP = 0x405e44
  · obtain ⟨_, _, selU, ripU, _, _, _⟩ :=
      direct_call_exec (dest := 0x405e30) m sel (by rw [he44]; decide +kernel) (by rw [he44]; decide +kernel) step
    exact ⟨selU, .panic (by rw [ripU]; decide)⟩
  · by_cases he34 : s.RIP = 0x405e34
    · obtain ⟨_, _, selU, ripU, _, _, _⟩ :=
        direct_call_exec (dest := 0x4003f0) m sel (by rw [he34]; decide +kernel) (by rw [he34]; decide +kernel) step
      exact ⟨selU, .panic (by rw [ripU]; decide)⟩
    · by_cases h3f1 : s.RIP = 0x4003f1
      · obtain ⟨_, _, selU, ripU, _, _, _⟩ :=
          direct_call_exec (dest := 0x400083) m sel (by rw [h3f1]; decide +kernel) (by rw [h3f1]; decide +kernel) step
        exact (enterSite_some_at_stop selU (.inl ripU) notStop).elim
      · have notSpec : s.RIP ∉ ([0x405e44, 0x405e34, 0x4003f1] : List (BitVec 64)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨he44, he34, h3f1⟩
        obtain ⟨selU, inR, _⟩ := table_step panic_table m sel pc notSpec step notStop
        exact ⟨selU, .panic inR⟩

/-! ### Any region -/

theorem crypto_run (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    {g : Ghost} {base h s i u es w'} (wf : Wf g)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (solo : Solo pid1 s) (sel : Control.selected s)
    {callE : Edge} (c : CertifiedInvocation .aesGcm callE 0x40125b) {r n}
    (path : LinuxUserProofs.Bridge.Path c.boundary n r c.final) (live : c.live r s)
    {f_crypto f_phase f_rec : CallFrame} (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
    (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400ea2)
    (cd : CryptoData g callE h s) :
    Solo pid1 u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨soloU, _, res⟩ := crypto_step wf cert auth invU step solo sel c path live stk cd
  rcases res with ⟨r', n', path', live', stkU, cdU⟩ | ⟨ripU, stkU, slU, gd⟩
  · exact ⟨soloU, .crypto callE c r' n' path' live' f_crypto f_phase f_rec stkU phCont recCont cdU⟩
  · exact ⟨soloU, .phase (rip_mem ripU (by decide +kernel)) f_phase f_rec stkU phCont recCont
      (PhaseData.at5b ripU slU gd)⟩

/-- A step of PID 1 keeps the walk in a region. -/
theorem region_run (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (machine : Receive.ReachedMachineInv)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    {g : Ghost} {base h s w i u es w'} (wf : Wf g) (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w') (parts : Sub.Kept.Parts h s)
    (step : Engine.step P s (.run i) = .next u es) (notStop : enterSite u = none)
    (solo : Solo pid1 s) (reg : Region g base h s) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have sel := selected_of_solo solo
  cases reg with
  | head j hj pc stk d => exact head_run wf inv invU parts step sel hj pc stk d
  | recd j lo hj pc f_rec stk recCont d => exact recd_run wf inv invU parts step sel lo hj pc stk recCont d
  | arm j lo hj pc f_phase f_rec stk phCont recCont d =>
    exact arm_run wf inv invU parts step sel lo hj pc stk phCont recCont d
  | crypto callE c r n path live f_crypto f_phase f_rec stk phCont recCont d =>
    obtain ⟨soloU, regU⟩ := crypto_run cert auth wf invU step solo sel c path live stk phCont recCont d
    exact ⟨selected_of_solo soloU, regU⟩
  | phase pc f_phase f_rec stk phCont recCont d =>
    exact phase_run liveFrames retAligned inv step notStop sel pc stk phCont recCont d
  | record pc f_rec stk recCont d => exact record_run liveFrames retAligned parts inv step notStop sel pc stk recCont d
  | wipe pc f_wipe f_rec stk wipeCont recCont d =>
    exact wipe_run liveFrames retAligned inv step notStop sel pc stk wipeCont recCont d
  | tail pc stk d => exact tail_run wf inv step notStop sel pc stk d
  | other pc stk =>
    exact other_run onlyStart replyFrame resumeFrame liveFrames retAligned machine inv step notStop sel pc stk
  | startExit pc => exact exit_run inv step notStop sel pc
  | panic pc => exact panic_run inv step notStop sel pc

/-! ### Steps of the environment -/

/-- Inside the AES call PID 1 is not at the return. -/
theorem crypto_not_ret {callE : Edge} {c : CertifiedInvocation .aesGcm callE 0x40125b} {r s}
    (live : c.live r s) (solo : Solo pid1 s) :
    ¬ (ParentUser s ∧ s.RIP.toNat = 0x40125b ∧ reg s .rsp = reg callE.before .rsp) := by
  have form := c.cert.covered live solo.current
  have sNotReached : ReleasePC.reached s.RIP.toNat = false := by
    obtain ⟨bytes, site, _⟩ := c.formBytes form
    have ipEq : r.RIP = s.RIP := (c.active live solo.current).1.rip
    exact crypto_site_not_reached (ipEq ▸ site)
  rintro ⟨_, ip, _⟩
  rw [ip] at sNotReached
  exact absurd sNotReached (by decide +kernel)

theorem CryptoData.snoc {g : Ghost} {callE : Edge} {h : List Edge} {s u : KernelState}
    (cd : CryptoData g callE h s)
    (notRet : ¬ (ParentUser s ∧ s.RIP.toNat = 0x40125b ∧ reg s .rsp = reg callE.before .rsp))
    (sm : Same s u) {e : Edge} (he : e.before = s) : CryptoData g callE (h ++ [e]) u := by
  obtain ⟨pre, post, hEq, inside⟩ := cd.hist
  refine { cd with hist := ⟨pre, post ++ [e], by simp [hEq], ?_⟩, slot := cd.slot.same sm }
  intro x mem
  rcases List.mem_append.mp mem with old | last
  · exact inside x old
  · rw [List.mem_singleton.mp last, he]; exact notRet

/-- A step of the environment keeps the walk in its region. -/
theorem region_view {g : Ghost} {base h s d u es} (view : SameProcessView s u) (solo : Solo pid1 s)
    (other : CryptoBridge.Other pid1 s d) (step : Engine.step P s d = .next u es)
    (stkEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h) (reg : Region g base h s) :
    Region g base (h ++ [⟨s, d, u, es⟩]) u := by
  have sm := same_of_view view
  cases reg with
  | head j hj pc stk dd => exact .head j hj (sm.rip.trans pc) (stkEq.trans stk) (dd.same sm)
  | recd j lo hj pc f_rec stk recCont dd =>
    exact .recd j lo hj (sm.rip.trans pc) f_rec (stkEq.trans stk) recCont (dd.same sm)
  | arm j lo hj pc f_phase f_rec stk phCont recCont dd =>
    exact .arm j lo hj (sm.rip.trans pc) f_phase f_rec (stkEq.trans stk) phCont recCont (dd.same sm)
  | crypto callE c r n path live f_crypto f_phase f_rec stk phCont recCont cd =>
    have nextLive := c.cert.frame live other step trivial
    exact .crypto callE c r n path nextLive f_crypto f_phase f_rec (stkEq.trans stk) phCont recCont
      (cd.snoc (crypto_not_ret live solo) sm rfl)
  | phase pc f_phase f_rec stk phCont recCont dd =>
    exact .phase (by rw [sm.rip]; exact pc) f_phase f_rec (stkEq.trans stk) phCont recCont (dd.same sm)
  | record pc f_rec stk recCont dd =>
    exact .record (by rw [sm.rip]; exact pc) f_rec (stkEq.trans stk) recCont (dd.same sm)
  | wipe pc f_wipe f_rec stk wipeCont recCont dd =>
    exact .wipe (by rw [sm.rip]; exact pc) f_wipe f_rec (stkEq.trans stk) wipeCont recCont (dd.same sm)
  | tail pc stk dd => exact .tail (by rw [sm.rip]; exact pc) (stkEq.trans stk) (dd.same sm)
  | other pc stk => exact .other (by rw [sm.rip]; exact pc) (stkEq.trans stk)
  | startExit pc => exact .startExit (sm.rip.trans pc)
  | panic pc => exact .panic (by rw [sm.rip]; exact pc)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
