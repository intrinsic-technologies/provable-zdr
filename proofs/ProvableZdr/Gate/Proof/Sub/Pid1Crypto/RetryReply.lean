import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.DrawStartOrigin
import ProvableZdr.Gate.Contracts.Receive.AttestMatchedDraw

/-! # One successful getrandom in the retry iteration

Recover the matched reply at the comparison, including both idle intervals and
the wrapper RET. A successful comparison identifies the 32 bytes in the seed
slot with the one transcript draw in this interval.
-/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Receive Sub.Kept

private theorem idle_users {a t rest} (path : DispatcherPath a rest t) (solo : Solo pid1 a)
    (idle : ∀ e ∈ rest, parentInstruction e = none) :
    ∀ e ∈ rest, ∃ task, e.before.external.task? pid1 = some task ∧ task.phase = .user := by
  induction path with
  | nil => simp
  | @cons a d u es tail t step _ _ ih =>
    let x : Edge := ⟨a,d,u,es⟩
    have same := (attest_draw_idle (Edges.cons step (fun _ => trivial) .nil)
      solo (show ∀ e ∈ [x], parentInstruction e = none by simpa [x] using idle x List.mem_cons_self)).1
    intro e mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact solo.user
    · exact ih (same.solo solo) (fun y hy => idle y (List.mem_cons_of_mem _ hy)) e rest

/-- After the reply, PID 1 stays in user mode up to the comparison, across
the actual RET and the idle decisions on either side of it. -/
private theorem ret_suffix_quiet {prior draw rest ret idle s w}
    (inv : Invariant installed ((prior ++ draw :: rest) ++ ret :: idle) s w)
    (solo : Solo pid1 draw.after) (clear : outstandingChild (prior ++ [draw]) = none)
    (before : ∀ e ∈ rest, parentInstruction e = none) (rip : parentInstruction ret = some 0x400157)
    (after : ∀ e ∈ idle, parentInstruction e = none) :
    (∀ x ∈ rest ++ ret :: idle, AttestDrawEdge x) ∧ (rxAt installed (rest ++ ret :: idle)).draws = [] := by
  obtain ⟨_, src⟩ := inv_split inv rfl
  have path := (last_segment (e := draw) src.reached).2
  obtain ⟨st, later⟩ := last_segment (e := ret) inv.reached
  obtain ⟨i, dec, sel, ip⟩ := parentInstruction_source rip
  have ext := (attest_draw_ret src.endpoint.refined.machine sel ip (dec ▸ st)).1
  have soloR := ((attest_draw_idle path solo before).1).solo solo
  have endSolo := soloR.of_tables (by unfold KernelTables; rw [ext])
  apply quiet_suffix_no_saved (pre := prior ++ [draw]) (by simpa using inv) clear
  intro x mem task en f carries
  have own : ∃ p, x.before.external.task? pid1 = some p ∧ p.phase = .user := by
    rcases List.mem_append.mp mem with l | r
    · exact idle_users path solo before _ l
    · rcases List.mem_cons.mp r with rfl | rr
      · exact soloR.user
      · exact idle_users later endSolo after _ rr
  obtain ⟨_, found, ph⟩ := own
  rw [f] at found
  cases found
  rcases carries with sys | ⟨_, blocked⟩ | restarting <;> simp_all

/-- The matched reply with its arguments, result and draw-free suffix. -/
theorem matched_reply_details (coverage : GateTransferCoverage)
    (joined : GetrandomContinuation) {h s w}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x401458) :
    ∃ pre draw suffix c, h = pre ++ draw :: suffix ∧ draw.call = some c ∧ c.tid = pid1 ∧ c.nr = 318 ∧
      c.args.arg1 = s.regValue .rbp ∧ c.result = some (s.regValue .rax).toInt ∧
      (∀ e ∈ suffix, AttestDrawEdge e) ∧ (rxAt installed suffix).draws = [] ∧
      (∀ e ∈ suffix, ∀ a, Control.gateByte e.after a = Control.gateByte e.before a) ∧
      parentInstruction draw = none ∧ ∀ e ∈ suffix, parentInstruction e ≠ some 0x401450 := by

  obtain ⟨pre,cs,ci,cu,body,t,j,v,es,delay,r,answers,z,log,rest,ret,idle,split,caller,ordinary,first,live,ip,wait,after,rip,endIdle⟩ :=
    joined inv active pc
  let before := pre ++ (⟨cs,.run ci,cu,[]⟩ : Edge) :: body
  let issue : Edge := ⟨t,.run j,v,es⟩
  let draw : Edge := ⟨r,.reply answers,z,log⟩
  let prior := before ++ issue :: delay
  have cut : h = (prior ++ draw :: rest) ++ ret :: idle := split
  obtain ⟨w',archive⟩ := inv.prefix prior.length draw (by simp [cut,List.append_assoc])
  have start : Invariant installed prior r w' := by simpa [cut,List.append_assoc] using archive
  obtain ⟨wi,ai⟩ := start.prefix before.length issue (by simp [prior])
  have src : Invariant installed before issue.before wi := by simpa [prior] using ai
  obtain ⟨step,path⟩ := last_segment (e := issue) start.reached
  have record : parentInstruction issue = some getrandomPrelude.issue := by
    simp [issue,parentInstruction,live.1,live.2,ip]
  have origin := attest_draw_issue_from_call src caller ordinary first record
  have installedEntry := attest_issue_installs_draw src origin step
  obtain ⟨p,pending,nr,arg,savedBP,clear⟩ := attest_getrandom_pending src step origin installedEntry live ip path wait
  obtain ⟨vx,postDraw⟩ := attest_after_edge (pre := prior) (e := draw) (tail := rest ++ ret :: idle)
    (show Invariant installed (prior ++ draw :: (rest ++ ret :: idle)) s w by simpa [cut,List.append_assoc] using inv)
  have executed := (last_segment (pre := prior) (e := draw) (post := rest ++ ret :: idle)
    (show Reached installed (prior ++ draw :: (rest ++ ret :: idle)) s by simpa [cut,List.append_assoc] using inv.reached)).1
  obtain ⟨selected,_,returnBP⟩ := attest_draw_resume start p pending nr executed
  obtain ⟨result,called⟩ : ∃ x, draw.call = some
      ⟨pid1,(Engine.syscallNumber p.entry.context).toNat,Engine.syscallArguments p.entry.context,x⟩ := by
    simp [draw,Edge.call,p.selected,pending]
  have noChild : outstandingChild (prior ++ [draw]) = none := by
    rw [outstandingChild_snoc,clear]
    simp [childAfter,called,nr]
  have domain : ProcessDomain z.external none := noChild ▸ postDraw.endpoint.refined.lifetime.domain
  obtain ⟨task,found,user⟩ := (Option.any_eq_true _ _).mp selected.2
  have solo : Solo pid1 z := ⟨selected.1,⟨task,found,by cases st : task.phase <;> simp_all [Task.Phase.isUser]⟩,
    domain.onlyTask,domain.noExternalZombie postDraw.endpoint.pid1Process⟩
  obtain ⟨ax,bp,framed⟩ := attest_draw_ret_window (cut ▸ inv) (draw := draw) solo
    after rip endIdle
  have value := attest_draw_reply_value (answers := answers) (es := log) p pending solo
  have sameBP := attest_draw_issue_argument src origin coverage
  have ptr : (Engine.syscallArguments p.entry.context).arg1 = s.regValue .rbp := by
    exact arg.trans (sameBP.trans (savedBP.symm.trans (returnBP.symm.trans bp.symm)))
  obtain ⟨quiet, empty⟩ := ret_suffix_quiet (cut ▸ inv) solo noChild after rip endIdle
  refine ⟨prior,draw,rest ++ ret :: idle,_,by simp [cut,List.append_assoc],value,rfl,by rw [nr]; rfl,
    ptr,by rw [ax],quiet,empty,framed,rfl,?_⟩
  intro x mem rec
  rcases List.mem_append.mp mem with early | late
  · rw [after x early] at rec; cases rec
  · rcases List.mem_cons.mp late with rfl | late
    · rw [rip] at rec; exact absurd rec (by decide)
    · rw [endIdle x late] at rec; cases rec

theorem matched_quiet_reply (coverage : GateTransferCoverage)
    (joined : GetrandomContinuation) {h s w}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x401458) :
    ∃ pre draw suffix c, h = pre ++ draw :: suffix ∧ draw.call = some c ∧ c.tid = pid1 ∧ c.nr = 318 ∧
      c.args.arg1 = s.regValue .rbp ∧ c.result = some (s.regValue .rax).toInt ∧
      (∀ e ∈ suffix, AttestDrawEdge e) ∧ (rxAt installed suffix).draws = [] ∧
      ∀ e ∈ suffix, ∀ a, Control.gateByte e.after a = Control.gateByte e.before a := by
  obtain ⟨pre,draw,suffix,c,eq,call,pid,nr,ptr,ret,quiet,empty,keep,_⟩ :=
    matched_reply_details coverage joined inv active pc
  exact ⟨pre,draw,suffix,c,eq,call,pid,nr,ptr,ret,quiet,empty,keep⟩

/-- A head visit and the single observed seed between that visit and the endpoint. -/
def HeadDraw (h : List Edge) (b : ByteArray) : Prop :=
  ∃ pre mid t v, h = pre ++ mid ∧ Invariant installed pre t v ∧ Control.selected t ∧
    t.RIP = 0x401450 ∧ (∀ e ∈ mid, AttestDrawEdge e) ∧ (rxAt installed mid).draws = [b]

theorem HeadDraw.extend {h later b} (d : HeadDraw h b)
    (quiet : ∀ e ∈ later, AttestDrawEdge e) (empty : (rxAt installed later).draws = []) :
    HeadDraw (h ++ later) b := by
  obtain ⟨pre, mid, t, v, eq, inv, sel, pc, edges, draws⟩ := d
  refine ⟨pre, mid ++ later, t, v, by simp [eq], inv, sel, pc, ?_, ?_⟩
  · intro e mem
    exact (List.mem_append.mp mem).elim (edges e) (quiet e)
  · rw [draws_append, draws, empty, List.append_nil]

/-- At a comparison with RAX = 32, the same 32 bytes occur in memory and as
the only observed getrandom since the preceding head. -/
theorem draw_at_comparison (handlers : Census.Pid1HandlerPremises) (machine : ReachedMachineInv)
    (cov : GateTransferCoverage) (visible : Pid1VisibleKept) (live : Coverage.Pid1LiveFramesOwn)
    (rets : Pid1RetAlignedOwn) (census : AttestSiteSteps MachineInv) (heads : DrawCompletionHead MachineInv)
    (joined : GetrandomContinuation) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401458)
    (ax : s.regValue .rax = 32) : ∃ b, b.size = 32 ∧ HeadDraw h b ∧ bytesAt s 0x4479f0 b := by
  obtain ⟨pre, e, tail, c, eq, call, pid, nr, buf, result, quiet, empty, keep⟩ :=
    matched_quiet_reply cov joined inv sel pc
  have tab := inv.extra.pid1Frames.2.2.2.2.1 sel (Sub.Pid1Stack.row_of_reached (by
    change ReleasePC.reached s.RIP.toNat = true; rw [pc]; decide +kernel))
  have bp : s.regValue .rbp = 0x4479f0 := (Census.Prov.retryRegisters_of_table
    (by change s.RIP.toNat ∈ Census.Prov.retryBody; rw [pc]; decide +kernel) tab).2.1
  have ptr : c.args.arg1.toNat = 0x4479f0 := by rw [buf, bp]; rfl
  rw [ax] at result
  obtain ⟨_, post⟩ := attest_after_edge (e := e) (eq ▸ inv)
  obtain ⟨_, present, _⟩ := post.endpoint.pid1Process.task
  obtain ⟨b, size, bytes⟩ := attest_draw_returned_bytes post.endpoint.refined.machine present pid ptr result
  obtain ⟨v, invE⟩ := inv_split inv eq
  have st := (last_segment (e := e) (eq ▸ inv.reached)).1
  have seen : rxDraw e = some b := by simp [rxDraw, call, pid, nr, bytes, guard]
  obtain ⟨c', edge, nr'⟩ := observed_draw_return handlers machine cov visible live rets census invE st seen
  have edgeDraw : AttestDrawEdge e := ⟨by simp [edge.empty], draw_log census edge nr',
    .inr ⟨c, 32, b, call, pid, nr, result, bytes⟩⟩
  obtain ⟨head, body, t, vh, cut, invH, selH, pcH, edgeH, emptyH⟩ := heads edge nr'
  obtain ⟨_, endTask, _⟩ := inv.endpoint.pid1Process.task
  have atEnd := returned_chunk_at (eq ▸ inv.reached) pid bytes (eq ▸ inv.endpoint.refined.machine) endTask
    (fun x m j _ => keep x m _)
  refine ⟨b, size, ⟨head, body ++ e :: tail, t, vh, by simp [eq,cut], invH, selH, pcH, ?_, ?_⟩,
    ptr ▸ atEnd⟩
  · intro x mem
    rcases List.mem_append.mp mem with inB | inT
    · exact edgeH x inB
    · exact (List.mem_cons.mp inT).elim (fun eq => eq ▸ edgeDraw) (quiet x)
  · rw [attest_draw_split call pid nr bytes, emptyH, empty]
    rfl

end ProvableZdr.Gate.Proof.Pid1Crypto
