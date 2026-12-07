import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentCutCases
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyGuard

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs CallSetup Census Sub.Kept Pid1Entries

/-- The descriptor load and the two register instructions immediately preceding each send. -/
private def loadPath (k : Fin 5) : Nat × Nat × Nat :=
  (#v[(0x400d7a,0x400d81,0x400d88), (0x400e53,0x400e5a,0x400e5f), (0x400f6a,0x400f71,0x400f76), (0x401068,0x40106f,0x401074), (0x401157,0x40115e,0x401163)] : Vector (Nat × Nat × Nat) 5)[k]

private def fdRow (k : Fin 5) : Row where
  anchors := [.at (loadPath k).1]
  live := [⟨(loadPath k).2.1,(loadPath k).2.2,[]⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fd_closed (k : Fin 5) : (fdRow k).closed = true := by
  revert k
  decide +kernel

private theorem loaded {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (ip : s.RIP.toNat ∈ [0x400d7a,0x400e53,0x400f6a,0x401068,0x401157]) :
    u.regValue .rdi = memLoad s.external 0x44e010 64 := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ip
  rcases ip with pc | pc | pc | pc | pc
  · exact (F400980P1.row400d7a.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) run).1.writes
  · exact (F400980P1.row400e53.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) run).1.writes
  · exact (F400980P2.row400f6a.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) run).1.writes
  · exact (F400980P2.row401068.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) run).1.writes
  · exact (F400980P2.row401157.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) run).1.writes

/-- A frame CALL takes RDI from the measured load of CONFIG+8 for that send. -/
private theorem descriptor_source (k : Fin 5) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = (loadPath k).2.2) :
    ∃ pre e rest v, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧ Control.selected e.before ∧
      e.before.RIP.toNat = (loadPath k).1 ∧ s.regValue .rdi = memLoad e.before.external 0x44e010 64 := by
  have bounds : (loadPath k).2.1 ≤ (loadPath k).2.2 := (show ∀ j : Fin 5, (loadPath j).2.1 ≤ (loadPath j).2.2 by decide) k
  obtain ⟨pre,e,v,rest,i,split,inv0,dec,on,anch,regs,_⟩ := Row.holds_regs_src (fdRow k) (fd_closed k)
    (by simp [fdRow]) rfl (by simp [fdRow]) inv src _ (.inl (Control.activeContext sel.1 sel.2))
    ⟨_,List.mem_singleton_self _,ip ▸ bounds,Nat.le_of_eq ip,List.nil_prefix⟩
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP.toNat = (loadPath k).1 := Nat.le_antisymm hi lo
    have loadSites : ∀ j : Fin 5, (loadPath j).1 ∈ [0x400d7a,0x400e53,0x400f6a,0x401068,0x401157] := by decide
    have reg : s.regValue .rdi = e.after.regValue .rdi := regs .rdi (by simp [fdRow])
    exact ⟨pre,e,rest,v,split,inv0,on,pc,reg.trans (loaded inv0 on (PhaseSrc.anchor_step inv split dec) (pc ▸ loadSites k))⟩
  · simp [fdRow] at bad

private theorem doc_buffer {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400d88) : s.regValue .rsi = 0x5510e1 := by
  obtain ⟨_,e,_,_,inv0,_,on,from_,run,cap⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
    ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous) (q := 0x400d81) inv src sel (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide)
  have eq : s.regValue .rsi = e.after.regValue .rsi := congrArg (fun c => c.get .rsi) cap
  exact eq.trans (F400980P1.row400d81.step inv0.endpoint.refined.machine on (BitVec.eq_of_toNat_eq from_) run).1.writes

/-- At all five frame-write arrivals, RSI addresses the encoded frame. The archived
RDI load names the send's descriptor, and the last instruction preserves kernel data. -/
theorem frame_registers {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites) :
    u.external = s.external ∧ u.regValue .rsi = 0x5510e1 ∧
    ∃ pre e rest v, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧ Control.selected e.before ∧
      (e.before.RIP.toNat,u.RIP.toNat) ∈ [(0x400d7a,0x400d8b),(0x400e53,0x400e66),(0x400f6a,0x400f7d),(0x401068,0x40107b),(0x401157,0x40116a)] ∧
      u.regValue .rdi = memLoad e.before.external 0x44e010 64 := by
  set_option maxRecDepth 65536 in
  have from_ := gate_sources [0x400d88,0x400e5f,0x400f76,0x401074,0x401163] ReleasePC.frameWrites
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) inv src sel run on target
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at from_
  rcases from_ with at_ | at_ | at_ | at_ | at_
  · have pc : s.RIP = 0x400d88 := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P1.row400d88 inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have next : u.RIP = 0x400d8b := eff.rip
    obtain ⟨pre,e,rest,v,split,inv0,active,ip,fd⟩ := descriptor_source 0 inv src sel at_
    refine ⟨ext,Eq.trans (eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl) (doc_buffer inv src sel pc),pre,e,rest,v,split,inv0,active,?_,?_⟩
    · rw [ip,next]; decide
    · exact Eq.trans (eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl) fd
  · have pc : s.RIP = 0x400e5f := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P1.row400e5f inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have next : u.RIP = 0x400e66 := eff.rip
    obtain ⟨pre,e,rest,v,split,inv0,active,ip,fd⟩ := descriptor_source 1 inv src sel at_
    refine ⟨ext,eff.writes,pre,e,rest,v,split,inv0,active,?_,?_⟩
    · rw [ip,next]; decide
    · exact Eq.trans (eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl) fd
  · have pc : s.RIP = 0x400f76 := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P2.row400f76 inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have next : u.RIP = 0x400f7d := eff.rip
    obtain ⟨pre,e,rest,v,split,inv0,active,ip,fd⟩ := descriptor_source 2 inv src sel at_
    refine ⟨ext,eff.writes,pre,e,rest,v,split,inv0,active,?_,?_⟩
    · rw [ip,next]; decide
    · exact Eq.trans (eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl) fd
  · have pc : s.RIP = 0x401074 := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P2.row401074 inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have next : u.RIP = 0x40107b := eff.rip
    obtain ⟨pre,e,rest,v,split,inv0,active,ip,fd⟩ := descriptor_source 3 inv src sel at_
    refine ⟨ext,eff.writes,pre,e,rest,v,split,inv0,active,?_,?_⟩
    · rw [ip,next]; decide
    · exact Eq.trans (eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl) fd
  · have pc : s.RIP = 0x401163 := BitVec.eq_of_toNat_eq at_
    obtain ⟨eff,ext⟩ := Pid1Entries.plain F400980P2.row401163 inv.endpoint.refined.machine sel pc run (fun _ => rfl)
    have next : u.RIP = 0x40116a := eff.rip
    obtain ⟨pre,e,rest,v,split,inv0,active,ip,fd⟩ := descriptor_source 4 inv src sel at_
    refine ⟨ext,eff.writes,pre,e,rest,v,split,inv0,active,?_,?_⟩
    · rw [ip,next]; decide
    · exact Eq.trans (eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl) fd

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
