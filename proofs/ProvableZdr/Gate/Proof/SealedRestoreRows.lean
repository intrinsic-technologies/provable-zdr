import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F400047
import ProvableZdr.Gate.Census.Rows.F4003f0
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Census.Rows.F405e1f
import ProvableZdr.Gate.Census.Rows.F405e30
import ProvableZdr.Gate.Census.Rows.F405e40
import ProvableZdr.Gate.Census.Rows.F406578
import ProvableZdr.Gate.Census.Rows.F406580
import ProvableZdr.Gate.Census.SpecialRows
import ProvableZdr.Gate.Proof.GateRouteStep
import ProvableZdr.Gate.Proof.SealedTail

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open Census Contracts.Wire CallSetup

/-- Each region lists the caller continuations that must still be on
the stack when executing its post-seal instructions. -/
private def regions (reply : Bool) : List (List Nat × List Nat) :=
  let outer := if reply then 0x400ecf else 0x400e4a
  [([0x40131e, 0x401325, 0x401327, 0x40132d, 0x401335, 0x402bd8, 0x402bda, 0x403af8,
    0x4057dd, 0x4057e4, 0x4057eb, 0x4057ec, 0x4057ee, 0x4057f0, 0x4057f2, 0x4057f4,
    0x4057f5], [0x400025,outer]),
   ([0x400025, 0x400028, 0x40002a, 0x40002d, 0x400034, 0x400039, 0x40003b, 0x40003e,
    0x400043, 0x400046], [outer]),
   ([0x400047, 0x400049, 0x400050, 0x400057, 0x40005a, 0x40005c, 0x400063, 0x40006a,
    0x40006d, 0x40006f, 0x400076, 0x40007d, 0x400080, 0x400082], [0x400043,outer]),
   ([0x406580, 0x406584, 0x406587, 0x40658c, 0x406590, 0x406593, 0x406595, 0x406599,
    0x40659c, 0x4065a4, 0x4065a8, 0x4065aa, 0x4065ac, 0x4065b0, 0x4065b1, 0x4065b3,
    0x4065b6, 0x4065bb, 0x4065c0], [0x403af8,0x400025,outer]),
   ([0x406578, 0x406579, 0x405e1f, 0x405e20, 0x405e23, 0x405e30, 0x405e31, 0x405e34,
    0x405e40, 0x405e41, 0x405e44, 0x4003f0, 0x4003f1], [])]

def SealRestoreLocation (reply : Bool) (frames : List CallFrame) (pc : BitVec 64) : Prop :=
  ∃ r ∈ regions reply, pc.toNat ∈ r.1 ∧ r.2 <+: frames.map (fun f => f.continuation.toNat)

private def rows := F400014.entries ++ F400047.entries ++ F4003f0.entries ++
  F4011a0P00.entries ++ F4011a0P06.entries ++ F4011a0P10.entries ++
  F4011a0P18.entries ++ F405e1f.entries ++ F405e30.entries ++
  F405e40.entries ++ F406578.entries ++ F406580.entries ++
  SpecialRows.entries

private theorem checked : StepRegion rows := by
  intro p mem
  simp only [rows,List.mem_append,or_assoc] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact F400014.step_region p h
  · exact F400047.step_region p h
  · exact F4003f0.step_region p h
  · exact F4011a0P00.step_region p h
  · exact F4011a0P06.step_region p h
  · exact F4011a0P10.step_region p h
  · exact F4011a0P18.step_region p h
  · exact F405e1f.step_region p h
  · exact F405e30.step_region p h
  · exact F405e40.step_region p h
  · exact F406578.step_region p h
  · exact F406580.step_region p h
  · exact SpecialRows.step_region p h

private def project (row : BitVec 64 × StepKind) : Option (Nat × GateMove) :=
  if routeSyntax row.1.toNat row.2 then some (row.1.toNat, GateMove.ofKind row.1.toNat row.2) else none

private theorem of_project {p : BitVec 64} {k : StepKind} {n : Nat} {m : GateMove}
    (h : project (p,k) = some (n,m)) :
    routeSyntax p.toNat k = true ∧ p.toNat = n ∧ GateMove.ofKind p.toNat k = m := by
  unfold project at h
  split at h
  · obtain ⟨same,move⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨‹_›,same,move⟩
  · cases h

private def inRegions (reply : Bool) (p : Nat × List Nat) : Bool :=
  (regions reply).any (fun r => p.1 ∈ r.1 && r.2.isPrefixOf p.2)

private def boundary (reply : Bool) (pc : Nat) : Bool :=
  pc == 0x400083 || pc == 0x40659f || pc == (if reply then 0x400ecf else 0x400e4a)

set_option maxRecDepth 16384 in
private theorem routing (reply : Bool) :
    ∀ r ∈ regions reply, ∀ pc ∈ r.1,
      ∃ row ∈ rows.filterMap project, row.1 = pc ∧ (row.2.targets pc r.2).isEmpty = false ∧
        ∀ q ∈ row.2.targets pc r.2, (boundary reply q.1 || inRegions reply q) = true := by
  cases reply <;> decide +kernel

/-- Execute the shared gate_phase epilogue, the record_phase stack restore,
the three image wipes, and the cold assertion paths. A return lands in
the matching gate_main tail or the next site. -/
theorem sealed_restore_step (reply : Bool) (live : Coverage.Pid1LiveFramesOwn)
    (aligned : Receive.Pid1RetAlignedOwn) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (loc : SealRestoreLocation reply (callStack h) s.RIP)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (SealRestoreLocation reply (callStack (h ++ [⟨s,.run i,u,es⟩])) u.RIP ∨
      u.RIP = (if reply then 0x400ecf else 0x400e4a) ∨ u.RIP = 0x400083 ∨ u.RIP = 0x40659f) := by
  obtain ⟨r,region,inside,stk⟩ := loc
  obtain ⟨⟨pc,move⟩,listed,rfl,nonempty,allowed⟩ := routing reply r region _ inside
  obtain ⟨⟨p,k⟩,row,projection⟩ := List.mem_filterMap.mp listed
  obtain ⟨valid,atPC,rfl⟩ := of_project projection
  have same : s.RIP = p := BitVec.toNat_inj.mp atPC.symm
  subst p
  obtain ⟨next,known,hit,knownFrames⟩ := gate_route_step live aligned inv sel stk (checked _ row) valid nonempty step
  refine ⟨next,?_⟩
  rcases Bool.or_eq_true_iff.mp (allowed _ hit) with cleared | stays
  · simp only [boundary,Bool.or_eq_true,beq_iff_eq] at cleared
    rcases cleared with (cleanup | aes) | main
    · exact .inr (.inr (.inl (BitVec.toNat_inj.mp cleanup)))
    · exact .inr (.inr (.inr (BitVec.toNat_inj.mp aes)))
    · right; left; cases reply <;> exact BitVec.toNat_inj.mp main
  · obtain ⟨rr,mem,ch⟩ := List.any_eq_true.mp stays
    obtain ⟨pc,smaller⟩ := Bool.and_eq_true_iff.mp ch
    exact .inl ⟨rr,mem,of_decide_eq_true pc,(List.isPrefixOf_iff_prefix.mp smaller).trans knownFrames⟩

theorem seal_restore_no_syscall (reply : Bool) {stack pc}
    (loc : SealRestoreLocation reply stack pc) (sys : pc ∈ syscallPCs) : False := by
  obtain ⟨r,reg,inside,_⟩ := loc
  have none : ∀ r ∈ regions reply, ∀ pc ∈ r.1, pc ∉ syscallPCs.map BitVec.toNat := by
    cases reply <;> decide +kernel
  exact none _ reg _ inside (List.mem_map.mpr ⟨_,sys,rfl⟩)

/-- The restore region starts with the precise return stack under the AES
CALL of either site. -/
theorem seal_restore_entry (reply : Bool) {stack : List CallFrame}
    (frames : (if reply then [0x403af8,0x400025,0x400ecf] else [0x400025,0x400e4a]) <+:
      stack.map (fun f => f.continuation.toNat)) :
    SealRestoreLocation reply stack (if reply then 0x4065a4 else 0x40131e) := by
  cases reply
  · exact ⟨(regions false)[0]!,by decide +kernel,by decide +kernel,frames⟩
  · exact ⟨(regions true)[3]!,by decide +kernel,by decide +kernel,frames⟩

private def replyPrepPCs : List Nat :=
  [0x403af3,0x406580,0x406584,0x406587,0x40658c,0x406590,0x406593,0x406595,0x406599,0x40659c,
   0x4065b1,0x4065b3,0x4065b6,0x405e40,0x405e41,0x405e44,0x405e30,0x405e31,0x405e34,0x4003f0,0x4003f1]

set_option maxRecDepth 16384 in
private theorem reply_prep_routes :
    ∀ pc ∈ replyPrepPCs, ∃ row ∈ rows.filterMap project, row.1 = pc ∧
      (row.2.targets pc []).isEmpty = false ∧
      ∀ q ∈ row.2.targets pc [], q.1 = 0x40659f ∨ q.1 = 0x400083 ∨ q.1 ∈ replyPrepPCs := by
  decide +kernel

/-- The REP length check leads to the AES marker or the cold bounds-error
path ending at cleanup. Before either marker no selected syscall is reached. -/
theorem reply_seal_before_syscall (machine : Receive.ReachedMachineInv)
    (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    {pre a edges s w} (inv : Invariant installed (pre ++ edges) s w)
    (path : DispatcherPath a edges s) (start : Control.selected a) (mark : a.RIP = 0x403af3)
    (clear : ∀ e ∈ edges, enterSite e.after = none) (selected : Control.selected s) :
    s.RIP ∉ syscallPCs := by
  let allowed := fun (_ : List CallFrame) (pc : BitVec 64) => pc.toNat ∈ replyPrepPCs
  have initial : SiteControl allowed pre a := site_control_selected start (by
    change a.RIP.toNat ∈ replyPrepPCs
    rw [mark]; decide)
  have final : SiteControl allowed (pre ++ edges) s := by
    apply site_control_along machine _ inv path initial clear
    intro h a w i u es old before sel ran unmarked
    obtain ⟨⟨_,move⟩,mem,rfl,targets,legal⟩ := reply_prep_routes _ (before _ (.inl ⟨sel,rfl⟩))
    obtain ⟨⟨p,k⟩,row,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨valid,same,rfl⟩ := of_project eq
    obtain rfl : p = a.RIP := BitVec.toNat_inj.mp same
    obtain ⟨next,_,hit,_⟩ := gate_route_step live aligned old sel List.nil_prefix (checked _ row) valid targets ran
    rcases legal _ hit with aes | cleanup | stays
    · change u.RIP.toNat = 0x40659f at aes
      simp [enterSite,next.1,next.2,aes,ReleasePC.failHeaders] at unmarked
    · change u.RIP.toNat = 0x400083 at cleanup
      simp [enterSite,next.1,next.2,cleanup,ReleasePC.failHeaders] at unmarked
    · exact site_control_selected (allowed := allowed) next stays
  intro sys
  have disjoint : ∀ p ∈ replyPrepPCs, p ∉ syscallPCs.map BitVec.toNat := by decide +kernel
  exact disjoint _ (final _ (.inl ⟨selected,rfl⟩)) (List.mem_map.mpr ⟨_,sys,rfl⟩)

end ProvableZdr.Gate.Proof
