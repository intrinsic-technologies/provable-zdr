import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Census.All

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge Census

/-- The assertion failure after READY has a straight sequence of calls to gate_stop.
Its first stack pivot retires every frame, including the call whose continuation is WEIGHTS. -/
private def panicPCs : List (BitVec 64) :=
  [0x406578,0x406579,0x405e1f,0x405e20,0x405e23,0x405e30,0x405e31,
   0x405e34,0x405e40,0x405e41,0x405e44,0x4003f0,0x4003f1,0x400083]

private theorem panicCall {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    {pc next : BitVec 64} (ip : s.RIP = pc) (size : gateCallLength pc.toNat = some 5)
    (dest : relativeBranchAt pc.toNat = some next) (mem : next ∈ panicPCs) :
    KernelTables s u ∧ u.RIP ∈ panicPCs := by
  obtain ⟨_,_,_,target,tables,_⟩ := Receive.direct_call_exec (dest := next)
    inv.endpoint.refined.machine sel (ip ▸ size) (ip ▸ dest) run
  exact ⟨tables,target ▸ mem⟩

private theorem panicRow {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (row : GateEffectSite) (ip : s.RIP = row.pc) {next : BitVec 64}
    (rip : ∀ t, (row.effect t).rip = next) (mem : next ∈ panicPCs) :
    KernelTables s u ∧ u.RIP ∈ panicPCs := by
  obtain ⟨hold,ext⟩ := row.step inv.endpoint.refined.machine sel ip run
  exact ⟨by unfold KernelTables; rw [ext],(hold.rip.trans (rip _)) ▸ mem⟩

private theorem panicAdvance {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es) (pc : s.RIP ∈ panicPCs) :
    (KernelTables s u ∧ u.RIP ∈ panicPCs) ∨ stackChange ⟨s,.run i,u,es⟩ = .retire := by
  simp only [panicPCs,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · exact .inl (panicRow inv sel run F406578.row406578 ip (next := 0x406579) (fun _ => rfl) (by decide))
  · exact .inl (panicCall inv sel run ip (next := 0x405e1f) (by decide +kernel) (by decide +kernel) (by decide))
  · exact .inl (panicRow inv sel run F405e1f.row405e1f ip (next := 0x405e20) (fun _ => rfl) (by decide))
  · exact .inl (panicRow inv sel run F405e1f.row405e20 ip (next := 0x405e23) (fun _ => rfl) (by decide))
  · exact .inl (panicCall inv sel run ip (next := 0x405e30) (by decide +kernel) (by decide +kernel) (by decide))
  · exact .inl (panicRow inv sel run F405e30.row405e30 ip (next := 0x405e31) (fun _ => rfl) (by decide))
  · exact .inl (panicRow inv sel run F405e30.row405e31 ip (next := 0x405e34) (fun _ => rfl) (by decide))
  · exact .inl (panicCall inv sel run ip (next := 0x4003f0) (by decide +kernel) (by decide +kernel) (by decide))
  · exact .inl (panicRow inv sel run F405e40.row405e40 ip (next := 0x405e41) (fun _ => rfl) (by decide))
  · exact .inl (panicRow inv sel run F405e40.row405e41 ip (next := 0x405e44) (fun _ => rfl) (by decide))
  · exact .inl (panicCall inv sel run ip (next := 0x405e30) (by decide +kernel) (by decide +kernel) (by decide))
  · exact .inl (panicRow inv sel run F4003f0.row4003f0 ip (next := 0x4003f1) (fun _ => rfl) (by decide))
  · exact .inl (panicCall inv sel run ip (next := 0x400083) (by decide +kernel) (by decide +kernel) (by decide))
  · exact .inr (F400083.step400083 inv sel ip run).2.1.2

private theorem panicFrameState {h s w} (inv : Invariant installed h s w)
    {f : CallFrame} (mem : f ∈ callStack h) {pc entry : BitVec 64}
    (caller : f.edge.before.RIP = pc) (len : gateCallLength pc.toNat = some 5)
    (dest : relativeBranchAt pc.toNat = some entry) (entryPC : entry ∈ panicPCs)
    (quiet : ¬ ChildWindow pc.toNat) :
    Solo pid1 s ∧ s.RIP ∈ panicPCs := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at mem
  | @snoc hist src d u es prev step ih =>
    let e : Edge := ⟨src,d,u,es⟩
    obtain ⟨c,arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist src c := by simpa using arch
    have placed : f ∈ adjustStack (callStack hist) (stackChange e) := by
      simpa only [e,callStack_snoc] using mem
    have afterOld (old : f ∈ callStack hist) (live : stackChange e ≠ .retire) : Solo pid1 u ∧ u.RIP ∈ panicPCs := by
      obtain ⟨solo,pc⟩ := ih prior old
      by_cases own : ∃ i, d = .run i
      · obtain ⟨i,rfl⟩ := own
        rcases panicAdvance prior (Receive.selected_of_solo solo) step pc with ⟨tables,hit⟩ | retired
        · exact ⟨solo.of_tables tables,hit⟩
        · exact (live retired).elim
      · obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
        · have same : u.RIP = src.RIP := (congrArg (fun t : KernelState => t.RIP) view.cpu).trans rfl
          exact ⟨view.solo solo,same ▸ pc⟩
        · exact no.elim
    cases act : stackChange e with
    | retire => simp [act,adjustStack] at placed
    | pop => exact afterOld (List.mem_of_mem_tail (by simpa [act,adjustStack] using placed)) (by rw [act]; intro eq; cases eq)
    | keep => exact afterOld (by simpa [act,adjustStack] using placed) (by rw [act]; intro eq; cases eq)
    | push g =>
      rcases (show f = g ∨ f ∈ callStack hist by simpa [act,adjustStack] using placed) with eq | old
      · subst g
        have one : f ∈ callStack [e] := by
          change f ∈ adjustStack [] (stackChange e)
          rw [act]
          exact List.mem_cons_self
        obtain ⟨edge,i,run,sel,_,_⟩ := callStack_origin one
        obtain same := List.mem_singleton.mp edge
        rw [same] at caller run sel
        change d = .run i at run
        subst d
        obtain ⟨tables,target⟩ := panicCall prior sel step caller len dest entryPC
        exact ⟨(dispatcher_solo prior.endpoint sel (caller ▸ quiet)).of_tables tables,target⟩
      · exact afterOld old (by rw [act]; intro eq; cases eq)

private theorem panicFrame_excludes {h s w f} (inv : Invariant installed h s w) (mem : f ∈ callStack h)
    {pc entry continuation : BitVec 64}
    (prevCall : previousStart continuation.toNat = some pc.toNat)
    (len : gateCallLength pc.toNat = some 5) (dest : relativeBranchAt pc.toNat = some entry)
    (entryPC : entry ∈ panicPCs) (quiet : ¬ ChildWindow pc.toNat)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3) :
    f.continuation ≠ continuation := by
  intro cont
  have prev := frame_caller_pc mem
  rw [cont,prevCall] at prev
  have caller : f.edge.before.RIP = pc := BitVec.toNat_inj.mp (Option.some.inj prev.symm)
  have pcs := (panicFrameState inv mem caller len dest entryPC quiet).2
  have bytes : panicPCs.all (fun ip => Qemu.image.byte (0x23000 + (ip.toNat-0x400000)) != 0xc3) = true := by
    decide +kernel
  have no := List.all_eq_true.mp bytes _ pcs
  simp [opcode] at no

/-- A live READY panic frame cannot return to 0x40133a. -/
theorem panicFrame_not_at_ret {h s w f} (inv : Invariant installed h s w) (mem : f ∈ callStack h)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3) : f.continuation ≠ 0x40133a :=
  panicFrame_excludes inv mem (pc := 0x401335) (entry := 0x406578)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) opcode

/-- A live overflow panic frame cannot return to 0x405734. -/
theorem overflowPanicFrame_not_at_ret {h s w f} (inv : Invariant installed h s w) (mem : f ∈ callStack h)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3) : f.continuation ≠ 0x405734 :=
  panicFrame_excludes inv mem (pc := 0x40572f) (entry := 0x405e40)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) opcode

end ProvableZdr.Gate.Proof.CallSetup
