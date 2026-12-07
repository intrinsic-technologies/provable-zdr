import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkClean
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkCleanClock
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkCleanHistory
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkCleanOrigin
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkCleanRow

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept Pid1Prov Pid1FdSources

private theorem ActiveClear.along {g} (start : ActiveClear (monAt installed g)) (rest : List Edge)
    (off : ∀ e ∈ rest, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 293) :
    ActiveClear (monAt installed (g ++ rest)) := by
  induction rest generalizing g with
  | nil => simpa using start
  | cons e rest ih =>
    simpa using ih (start.snoc (off e List.mem_cons_self)) (fun x mx => off x (List.mem_cons_of_mem _ mx))

private theorem clearBeforeAnchor {h s w g e tail keys i}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (split : h = g ++ e :: tail) (sel : Control.selected e.before)
    (phase : (monAt installed h).session.phase = .starting keys i)
    (anchor : beforeFirst.Anchored g e) : ActiveClear (monAt installed g) := by
  obtain ⟨_,prior⟩ := inv_at inv split
  have earlier := src_at src split
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · have source (which : Launch.Pipe2Which) (pc : e.before.RIP.toNat = pipeFall which) :
        ActiveClear (monAt installed g) := by
      obtain ⟨i,q,active,row,pipes⟩ := activeOccupied_at_fall which prior earlier sel pc
      constructor
      intro j r active' row' size
      cases Option.some.inj (active'.symm.trans active)
      cases Option.some.inj (row'.symm.trans row)
      omega
    simp only [beforeFirst,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · have pc : e.before.RIP.toNat = 0x400000 := Nat.le_antisymm hi lo
      have start : ActiveClear (monAt installed []) := ⟨fun _ _ no => by cases no⟩
      simpa using start.along g (fun x mx c seen who =>
        (noCallBeforeEntry prior earlier sel pc x mx c seen who).elim)
    · have pc : e.before.RIP = 0x4036e0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      rcases cleanClockReturn prior earlier sel pc with terminal | ⟨k,r,act,row,sampled⟩
      · have term : Launch.isTerminalPhase (monAt installed (h.take g.length)).session.phase = true := by
          simpa [split] using terminal
        have later := MTruncate.terminal_persists inv.endpoint.monitor
          (fun k lt => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)) term h.length (by simp [split])
        simp [phase,Launch.isTerminalPhase] at later
      · constructor
        intro j r' active' row' _ unset
        cases Option.some.inj (active'.symm.trans act)
        cases Option.some.inj (row'.symm.trans row)
        simp [unset] at sampled
    · exact source .first (Nat.le_antisymm hi lo)
    · exact source .second (Nat.le_antisymm hi lo)
    · exact source .third (Nat.le_antisymm hi lo)
  · cases bad

/-- A prior failed allocation cannot leave its preparation flag set when PID 1
enters the first pipe wrapper again. Every path from a result test crosses a
successful allocation or the preparation clock before it can reenter this row. -/
theorem cleanBeforeFirst : CleanBeforeFirst := by
  intro h s w keys i q inv src pend phase rec size
  obtain ⟨c,_,nr,_⟩ := pend.call
  have issue := (PipeSlots.pending_caller inv src c nr).1
  have here := here_pending c
  have live : ∃ p ∈ beforeFirst.live, onSpan h (savedIssueContext c.entry) p := by
    refine ⟨_,List.mem_cons_self,?_,?_,List.nil_prefix⟩
    · change 0x400001 ≤ (savedIssueContext c.entry).RIP.toNat
      rw [issue]; decide
    · change (savedIssueContext c.entry).RIP.toNat ≤ 0x400116
      rw [issue]; decide
  obtain ⟨g,e,v,tail,j,cut,_,dec,sel,anchor,_,_,stay,_⟩ := beforeFirst.holds_regs_src
    beforeFirst_closed (fun _ bad => by cases bad) rfl (fun _ bad => by cases bad) inv src _ here live
  obtain ⟨_,path⟩ := last_segment (e := e) (cut ▸ inv.reached)
  let spans := beforeFirst.live ++ beforeFirst.anchors
  have dst : PrepOnSpans spans s := by
    intro ctx hs _
    obtain rfl := Here.unique hs here
    obtain ⟨p,m,on⟩ := live
    exact ⟨p,List.mem_append_left _ m,has_of_on on⟩
  have positions (x : Edge) (mem : x ∈ tail) : PrepOnSpans spans x.before := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem mem
    intro ctx hs real
    obtain ⟨p,m,on⟩ := stay l x r eq ctx hs real
    exact ⟨p,m,has_of_on on⟩
  have targets := (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepSpans ProvableZdr.Gate.Proof.Sub.ChildSetup.after_all)
    path positions dst
  have start := (clearBeforeAnchor inv src cut sel phase anchor).snoc (e := e) (fun _ hit _ => by
    have no : e.call = none := by cases e; cases dec; rfl
    rw [no] at hit; cases hit)
  have clear := start.along tail (fun x mem c hit who nr => by
    obtain ⟨l,r,split⟩ := List.append_of_mem mem
    have all : h = (g ++ e :: l) ++ x :: r := by simp [cut,split]
    obtain ⟨on,pc⟩ := pipeCallTarget inv src all hit who nr
    obtain ⟨p,m,has⟩ := targets x mem _ (here_capture on)
      (by change ReleasePC.reached x.after.RIP.toNat = true; rw [pc]; decide +kernel)
    change p.has x.after.RIP.toNat = true at has
    rw [pc] at has
    exact Bool.noConfusion (((by decide : ∀ p ∈ beforeFirst.live ++ beforeFirst.anchors,
      p.has 0x400117 = false) p m).symm.trans has))
  have final : ActiveClear (monAt installed h) := by simpa [cut] using clear
  obtain ⟨_,active,r,row,_,_,none,_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor phase
  cases Option.some.inj (rec.symm.trans row)
  exact final.holds i _ active row size none

end ProvableZdr.Gate.Proof.Sub.ChildSetup
