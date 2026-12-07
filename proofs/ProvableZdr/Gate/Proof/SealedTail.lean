import ProvableZdr.Gate.Proof.SealedMainRows
import ProvableZdr.Gate.Proof.PublicSiteIssues
import ProvableZdr.Gate.Proof.PublicMachineReturns
import ProvableZdr.Gate.Census.Rows.F400330

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open Contracts.Wire CallSetup Census

private def sleepPCs := F400330.entries.map fun row => row.1.toNat

/-- Control after the seal or launch returns to gate_main, including frames
inside the scalar writer and the absolute-deadline sleep wrapper. -/
def SealedTailLocation (reply : Bool) (frames : List CallFrame) (pc : BitVec 64) : Prop :=
  FailLocation frames pc ∨ pc.toNat ∈ sealedMainPCs reply ∨
    ((pc ∈ writePrelude.sites ∨ pc = writePrelude.issue ∨ pc = 0x400170) ∧
      ∃ f tail, frames = f :: tail ∧ f.continuation = (if reply then 0x400f82 else 0x400e6b)) ∨
    (reply = true ∧ pc.toNat ∈ sleepPCs ∧ ∃ f tail, frames = f :: tail ∧ f.continuation = 0x400f5b)

private theorem sleep_step_to_issue {h s w i u es f tail} (inv : Invariant installed h s w)
    (sel : Control.selected s) (loc : s.RIP.toNat ∈ sleepPCs)
    (head : callStack h = f :: tail) (back : f.continuation = 0x400f5b)
    (before : s.RIP ≠ 0x40034b) (step : Engine.step P s (.run i) = .next u es) :
    SiteControl (SealedTailLocation true) (h ++ [⟨s,.run i,u,es⟩]) u := by
  let e := Edge.mk s (.run i) u es
  have keep : ∀ n ∈ sleepPCs, n ≠ 0x40034b → gateKeepsFrames n = true := by decide +kernel
  have afterHead : callStack (h ++ [e]) = f :: tail := by
    rw [callStack_snoc,stackChange_of_keepPC (e := e) (keep _ loc (fun eq => before (BitVec.toNat_inj.mp eq)))]
    exact head
  have allowed {p : BitVec 64} (mem : p.toNat ∈ sleepPCs) : SealedTailLocation true (callStack (h ++ [e])) p :=
    .inr (.inr (.inr ⟨rfl,mem,f,tail,afterHead,back⟩))
  by_cases issue : s.RIP = 0x400349
  · obtain ⟨task,entry,found,phase,issued,_,_⟩ := F400330.step400349 inv sel issue step
    have ret : entry.returnPoint.rip = 0x40034b := by rw [issued.ret,issue]; rfl
    rintro ctx (⟨selected,rfl⟩ | ⟨other,lookup,parked⟩ | ⟨other,saved,v,lookup,carries,rfl⟩)
    · have user := selected.2
      simp [found,phase,Task.Phase.isUser] at user
    · cases Option.some.inj (found.symm.trans lookup)
      rw [phase] at parked
      cases parked
    · cases Option.some.inj (found.symm.trans lookup)
      rw [phase] at carries
      rcases carries with pending | ⟨_,impossible⟩ | ⟨_,impossible⟩
      · cases Task.Phase.syscall.inj pending
        apply allowed
        change entry.returnPoint.rip.toNat ∈ sleepPCs
        rw [ret]; decide +kernel
      · cases impossible
      · cases impossible
  · have listed : ∀ p ∈ sleepPCs, p ≠ 0x400349 → p ≠ 0x40034b →
        ∃ dst ∈ sleepPCs, (BitVec.ofNat 64 p,StepKind.ord .keep (.fall (BitVec.ofNat 64 dst))) ∈ F400330.entries ∧ dst < 2^64 := by
      decide +kernel
    obtain ⟨dst,mem,row,small⟩ := listed _ loc (fun eq => issue (BitVec.toNat_inj.mp eq))
      (fun eq => before (BitVec.toNat_inj.mp eq))
    obtain ⟨tables,_,landed,_,_⟩ := F400330.step_region _ row inv sel (by simp) step
    apply site_control_selected (allowed := SealedTailLocation true) ⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩
    apply allowed
    rw [landed,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    exact mem

/-- Every selected instruction after either return stays in the tail until
a new site marker, including a sleep that blocks or a write that awaits credit. -/
theorem sealed_tail_step (reply : Bool) (returns : PublicReturnFrames)
    (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (loc : SealedTailLocation reply (callStack h) s.RIP) (step : Engine.step P s (.run i) = .next u es)
    (clear : enterSite u = none) : SiteControl (SealedTailLocation reply) (h ++ [⟨s,.run i,u,es⟩]) u := by
  rcases loc with shared | main | ⟨inside,f,tail,head,back⟩ | ⟨rfl,inside,f,tail,head,back⟩
  · exact fun ctx src => .inl (fail_region_step @fail_straight_rows @returns inv sel shared step clear ctx src)
  · obtain ⟨next,stay | endMain | scrub | ⟨f,tail,head,⟨write,back⟩ | ⟨rfl,sleep,back⟩⟩⟩ :=
      sealed_main_step reply inv sel main step
    · exact site_control_selected (allowed := SealedTailLocation reply) next (.inr (.inl stay))
    · apply site_control_selected (allowed := SealedTailLocation reply) next
      exact .inl (.inl (endMain ▸ (by decide +kernel)))
    · apply site_control_selected (allowed := SealedTailLocation reply) next
      exact .inl (.inl (scrub ▸ (by decide +kernel)))
    · apply site_control_selected (allowed := SealedTailLocation reply) next
      exact .inr (.inr (.inl ⟨.inl (write ▸ writePrelude.begins),f,tail,head,back⟩))
    · apply site_control_selected (allowed := SealedTailLocation true) next
      exact .inr (.inr (.inr ⟨rfl,sleep ▸ (by decide +kernel),f,tail,head,back⟩))
  · rcases inside with before | issue | done
    · exact write_wrapper_control (allowed := SealedTailLocation reply) inv sel (.inl before) head
        (fun _ _ saved pc => .inr (.inr (.inl ⟨pc,f,tail,saved,back⟩))) step
    · exact write_wrapper_control (allowed := SealedTailLocation reply) inv sel (.inr issue) head
        (fun _ _ saved pc => .inr (.inr (.inl ⟨pc,f,tail,saved,back⟩))) step
    · obtain ⟨g,rest,same,top,_⟩ := returns inv sel (.inl done)
      obtain ⟨rfl,_⟩ := List.cons.inj (head.symm.trans same)
      obtain ⟨ip,_,ext⟩ := gate_ret_step inv.endpoint.refined.machine sel
        (by rw [done]; decide) (by rw [done]; decide) (by rw [done]; decide +kernel) step
      apply site_control_selected (allowed := SealedTailLocation reply) (by simpa only [Control.selected,ext] using sel)
      apply Or.inr ∘ Or.inl
      rw [ip,top,back]
      cases reply <;> decide +kernel
  · by_cases ret : s.RIP = 0x40034b
    · obtain ⟨g,rest,same,slot⟩ := aligned inv sel (by rw [ret]; decide) (by rw [ret]; decide)
        (by rw [ret]; decide +kernel)
      obtain ⟨rfl,_⟩ := List.cons.inj (head.symm.trans same)
      have top := (live inv _ (by rw [head]; exact List.mem_cons_self)).stackTop_eq sel slot
      obtain ⟨tables,_,_,ip⟩ := F400330.step40034b inv sel ret step
      apply site_control_selected (allowed := SealedTailLocation true) ⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩
      apply Or.inr ∘ Or.inl
      rw [ip,top,back]; decide +kernel
    · exact sleep_step_to_issue inv sel inside head back ret step

end ProvableZdr.Gate.Proof
