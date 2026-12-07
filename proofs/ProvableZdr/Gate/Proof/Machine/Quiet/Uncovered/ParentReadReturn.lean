import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentHeader
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameTrace
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSrc

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Pid1Entries Sub.Kept

private theorem rip_eq {s : KernelState} {n : Nat} (pc : s.RIP.toNat = n) (small : n < 2^64) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [pc]; exact (Nat.mod_eq_of_lt small).symm)

private def checks := ReleasePC.readRet :: ReleasePC.readChecks

/-- The sources archived at the actual edges suffice for the read wrapper and
the header/body walk, including when the parent was parked at an earlier edge. -/
theorem read_trace {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Skel h s ∧ Walk h s ∧ Pid1Entries.FrameBoundary.Waits h s := by
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s →
    Skel h s ∧ Walk h s ∧ Pid1Entries.FrameBoundary.Waits h s)
    (fun _ loaded _ => ⟨Skel.boot loaded, Walk.boot loaded, FrameBoundary.waits_boot loaded⟩)
    ?_ inv).1 src
  intro h e ih _ w arch step next
  have prior := src_prefix next (pre := h) (e := e) (tail := []) rfl
  obtain ⟨sk, walk, waits⟩ := ih prior
  apply (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameTrace
    ProvableZdr.Gate.Proof.Pid1Entries.FrameBoundary.trace_step)
    arch (parts_of_src prior) prior.extra.session _ sk walk waits step
  intro pre x tail split
  have atSource := src_prefix prior split
  exact ⟨parts_of_src atSource, atSource.extra.session⟩

private theorem into_checks {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ checks) :
    s.RIP.toNat ∈ checks ++ ReleasePC.readWrapper := by
  set_option maxRecDepth 65536 in
  have sweep : All.allEntries.all (Pid1Entries.intoOk (checks ++ ReleasePC.readWrapper) checks) = true := by
    decide +kernel
  set_option maxRecDepth 65536 in
  have calls : All.allEntries.all (Pid1Entries.callOk checks) = true := by decide +kernel
  rcases into_genS _ _ sweep calls (by decide +kernel) inv src sel run on target with
    prev | ⟨f, tail, head, rd, _⟩
  · exact prev
  have caller := readCaller_iff.mpr ⟨f, by rw [head]; rfl, rd⟩
  have wrap : s.RIP.toNat ∈ Pid1Entries.wrapperPCs :=
    (read_trace inv src).1.inWrapper caller _ (Control.activeContext sel.1 sel.2)
  exact (show ∀ pc ∈ Pid1Entries.wrapperPCs, pc ∈ checks ++ ReleasePC.readWrapper by decide) _ wrap

private theorem row_frame {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (row : GateEffectSite) (pc : s.RIP = row.pc)
    (noMem : ∀ s, WriteCensus.effectNoMemWrites (row.effect s) = true)
    (rax : ∀ s, (.reg 0) ∉ (row.effect s).components) :
    u.external = s.external ∧ u.regValue .rax = s.regValue .rax := by
  obtain ⟨eff, ext⟩ := Pid1Entries.plain row inv.endpoint.refined.machine sel pc step noMem
  exact ⟨ext, eff.agrees.agree (.reg 0) (rax _) rfl⟩

private theorem jump_frame {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (f : JumpForm) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (checked : f.check s.RIP = true) :
    u.external = s.external ∧ u.regValue .rax = s.regValue .rax := by
  obtain ⟨_, ext, regs, _⟩ := Receive.jumpForm_step_exact f inv.endpoint.refined.machine sel lo hi checked step
  exact ⟨ext, by simp only [X86.State.regValue, regs]⟩

/-- A step within the return checks keeps both the copied bytes and the signed
syscall result. The same facts hold at the wrapper RET that enters the checks. -/
private theorem check_frame {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (fromPC : s.RIP.toNat ∈ checks) :
    u.external = s.external ∧ u.regValue .rax = s.regValue .rax := by
  simp only [checks, ReleasePC.readRet, ReleasePC.readChecks, List.mem_cons, List.mem_nil_iff, or_false]
    at fromPC
  rcases fromPC with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  all_goals replace pc := rip_eq pc (by decide)
  · have atRet : s.RIP = 0x4000d0 := pc
    have ext := (gate_ret_step inv.endpoint.refined.machine sel (by rw [atRet]; decide)
      (by rw [atRet]; decide) (by rw [atRet]; decide +kernel) step).2.2
    exact ⟨ext, (ret_regs inv.endpoint.refined.machine sel atRet step).1⟩
  · exact row_frame inv sel step F400980P0.row400b7e pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · apply jump_frame inv sel step (.jcc8 4 0xec) <;> rw [pc] <;> decide +kernel
  · exact row_frame inv sel step F400980P0.row400b84 pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · apply jump_frame inv sel step (.jcc32 14 0xfffffe19) <;> rw [pc] <;> decide +kernel
  · exact row_frame inv sel step F400980P0.row400b8d pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · apply jump_frame inv sel step (.jcc32 2 0xfffffe10) <;> rw [pc] <;> decide +kernel
  · exact row_frame inv sel step F400980P0.row400b96 pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · exact row_frame inv sel step F400980P0.row400b99 pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · apply jump_frame inv sel step (.jcc8 5 0xd2) <;> rw [pc] <;> decide +kernel
  · exact row_frame inv sel step F400980P1.row400cf0 pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · apply jump_frame inv sel step (.jcc8 4 0xec) <;> rw [pc] <;> decide +kernel
  · exact row_frame inv sel step F400980P1.row400cf6 pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · apply jump_frame inv sel step (.jcc32 14 0xfffffca7) <;> rw [pc] <;> decide +kernel
  · exact row_frame inv sel step F400980P1.row400cff pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · apply jump_frame inv sel step (.jcc32 2 0xfffffc9e) <;> rw [pc] <;> decide +kernel
  · exact row_frame inv sel step F400980P1.row400d08 pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · exact row_frame inv sel step F400980P1.row400d0b pc (fun _ => rfl) (fun _ => of_decide_eq_true rfl)
  · apply jump_frame inv sel step (.jcc8 5 0xd2) <;> rw [pc] <;> decide +kernel

private theorem returned_step {h s w i u es} (inv : Invariant installed h s w)
    (hist : h ≠ []) (sel : Control.selected s) (site : siteAt h s = .readFrame)
    (pc : s.RIP.toNat ∈ checks) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) :
    ReturnedRead installed (h ++ [⟨s,.run i,u,es⟩]) u := by
  let e := Edge.mk s (.run i) u es
  obtain ⟨ext, rax⟩ := check_frame inv sel step pc
  obtain ⟨pre, post, callPre, issued, finish, c, ret, p, base, copied, ch, split, origin,
    atCall, call, who, nr, result, value, fd, cursor, ptr, count, pos, intr⟩ :=
    ((inv.endpoint.refined.wire hist).returnedRead sel site pc).completed
  have fresh := (show ∀ k ∈ checks,
    k ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites by decide) _ pc
  have now := origin.snoc e (fun _ _ => fresh) (fun _ _ => quiet.1) (by simp)
  refine ⟨pre, post ++ [e], callPre, issued, finish, c, ret, p, base, copied, ch, by simp [split, e],
    now, atCall, call, who, nr, result, by rwa [rax], fd, cursor, ptr, count, ?_, ?_⟩
  · intro positive
    obtain ⟨bs, read, size, bound, stored⟩ := pos positive
    exact ⟨bs, read, size, bound, by simpa only [bytesAt, memory, ext] using stored⟩
  · intro minus
    have old := intr minus
    exact ⟨by simpa only [quiet.2.2.2.2] using old.pending, old.remaining,
      by simpa only [bytesAt, memory, ext] using old.buffer,
      by simpa only [quiet.2.2.2.2] using old.header⟩

private theorem check_source {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (ordinary : s.RIP ∉ CallSetup.syscallPCs) (on : Control.selected u)
    (target : u.RIP.toNat ∈ checks) : s.RIP.toNat ∈ checks := by
  rcases List.mem_append.mp (into_checks inv src sel step on target) with pc | wrap
  · exact pc
  simp only [ReleasePC.readWrapper, List.mem_cons, List.mem_nil_iff, or_false] at wrap
  rcases wrap with pc | pc | pc | pc | pc
  all_goals replace pc := rip_eq pc (by decide)
  · have dest : u.RIP = 0x4000c3 := (Pid1Entries.plain F4000c0.row4000c0 inv.endpoint.refined.machine sel pc step (fun _ => rfl)).1.rip
    rw [dest] at target; exact absurd target (by decide)
  · have dest : u.RIP = 0x4000c6 := (Pid1Entries.plain F4000c0.row4000c3 inv.endpoint.refined.machine sel pc step (fun _ => rfl)).1.rip
    rw [dest] at target; exact absurd target (by decide)
  · have dest : u.RIP = 0x4000c9 := (Pid1Entries.plain F4000c0.row4000c6 inv.endpoint.refined.machine sel pc step (fun _ => rfl)).1.rip
    rw [dest] at target; exact absurd target (by decide)
  · have dest : u.RIP = 0x4000ce := (Pid1Entries.plain F4000c0.row4000c9 inv.endpoint.refined.machine sel pc step (fun _ => rfl)).1.rip
    rw [dest] at target; exact absurd target (by decide)
  · exact (ordinary (pc ▸ (by decide))).elim

/-- Every selected arrival at either read caller's checks retains the completed
read, including a short positive copy and an interrupted retry. -/
theorem read_checks {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (ordinary : s.RIP ∉ CallSetup.syscallPCs) (on : Control.selected u)
    (target : u.RIP.toNat ∈ ReleasePC.readRet :: ReleasePC.readChecks) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have prev := check_source inv src sel step ordinary on target
  have ext := (check_frame inv sel step prev).1
  have facts := (show ∀ n ∈ checks, Pid1Entries.quietPC n = true ∧
    n ∉ [ReleasePC.headerLoop, ReleasePC.headerRead] ∧ n ∉ [ReleasePC.bodyLoop, ReleasePC.bodyRead] ∧
    n ∉ ReleasePC.frameWrites ∧ n ∉ ReleasePC.readWrapper ∧ n ∉ ReleasePC.writeWrapper ∧
    n ∉ ReleasePC.writeRet :: ReleasePC.writeChecks ∧ n < ReleasePC.recordScrub by decide) _ target
  obtain ⟨unmarked, hd, bd, frames, read, write, sent, below⟩ := facts
  have none := Pid1Entries.enterSite_none_of_quiet unmarked
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  constructor
  · intro header _ hit
    cases header
    · exact (bd hit).elim
    · exact (hd hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · exact fun _ hit => (frames hit).elim
  · intro d v ev c _ _ call pid; exact (Successor.user_no_call on call pid).elim
  · exact fun _ _ hit => (read hit).elim
  · exact fun _ _ hit => (write hit).elim
  · intro _ site _
    exact returned_step inv hist sel (owner ▸ site) prev step quiet
  · exact fun _ _ hit => (sent hit).elim
  · exact fun _ lo _ => (Nat.not_le_of_lt below lo).elim
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory, ext])

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
