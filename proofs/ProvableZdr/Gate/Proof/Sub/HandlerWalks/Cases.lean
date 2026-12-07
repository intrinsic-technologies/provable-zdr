import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Assembly

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser
open Pid1OpenSites.Launch

/-- The source and two observation projections used by the monitor's per-number equations. -/
structure CallSource (h : List Edge) (w : Cursor) (e : Edge) (c : Call) (i : Nat) (q : Attempt) : Prop where
  inv : Invariant installed h e.before w
  mi : MachineInv e.before
  site : siteAt h e.before = .launch
  step : Engine.step P e.before e.decision = .next e.after e.events
  cs : CallStep h e c i q
  post : ¬Prepare h e.before
  quiet : e.events.filterMap installed.vsock.output = []
  log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests

/-- An update which does not alter the fields used by the attempt history. -/
inductive PassiveEdit
  | same | slept | cleanup

def PassiveEdit.apply : PassiveEdit → Attempt → Attempt
  | .same => id
  | .slept => fun x => {x with killSleep := true}
  | .cleanup => fun x => {x with cleanupNeeded := true}

/-- The non-transport arms of the monitor. A wait mismatch records the attempted child's
arguments so that accounting can use the actual kernel target. -/
inductive PassiveCall (c : Call) (q : Attempt) : Prop
  | blocked : c.result = none → c.nr ∈ [0, 61, 230] → PassiveCall c q
  | close : c.nr = 3 → PassiveCall c q
  | sleep : c.nr = 230 → PassiveCall c q
  | readError {n : Int} : c.nr = 0 → c.result = some n → n < 0 → PassiveCall c q
  | waitMismatch {tid n} : c.nr = 61 → c.result = some n → q.child = some tid →
      c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 → 0 ≤ n → n ≠ Int.ofNat tid.val →
      PassiveCall c q

/-- The monitor inputs for a result which leaves the active attempt unchanged. -/
inductive Unmodified (c : Call) (q : Attempt) : Option Input → Prop
  | blocked : c.result = none → c.nr ∈ [0, 61, 230] → Unmodified c q none
  | interrupted : c.nr = 0 → c.result = some (-4) → Unmodified c q none
  | readError {n} : c.nr = 0 → c.result = some n → n < 0 → n ≠ -4 → Unmodified c q (some .fatal)
  | waitMismatch {tid n} : c.nr = 61 → c.result = some n → q.child = some tid →
      c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 → 0 ≤ n → n ≠ Int.ofNat tid.val →
      Unmodified c q (some .fatal)

abbrev MonitorRow (nr : Nat) (R : Edge → Call → Monitor → Attempt → Int → (Attempt → Attempt) → Prop) :=
  ∀ {h w e c i q n f}, CallSource h w e c i q → c.nr = nr → c.result = some n →
    R e c (monAt installed h) q n f → ∃ input, RowUpdate h e i f input

/-- Monitor equations used by the case split. The close equation includes the unchanged branch
when the active attempt has no child, which is needed after a deadline overflow. -/
structure MonitorRows : Prop where
  fork : MonitorRow 57 ForkRow
  kill : MonitorRow 62 KillRow
  wait : MonitorRow 61 WaitRow
  read : MonitorRow 0 ReadRow
  unmodified : ∀ {h w e c i q input}, CallSource h w e c i q → Unmodified c q input →
    RowUpdate h e i id input
  sleep : ∀ {h w e c i q n t k r keys j k' r'}, CallSource h w e c i q → c.nr = 230 → c.result = some n →
    (monAt installed h).session.phase = .waitingToKill keys j k' r' → q.t = some t →
    requestDeadlines t (monAt installed h).session.lifetimeMs = some (k,r) →
    c.args.arg1 = 1 → c.args.arg2 = 1 → timespec e.before c.args.arg3 = some k →
    ∃ edit input, RowUpdate h e i (PassiveEdit.apply edit) input
  close : ∀ {h w e c i q n}, CallSource h w e c i q → c.nr = 3 → c.result = some n →
    q.t.isSome = true → ∃ edit input, RowUpdate h e i (PassiveEdit.apply edit) input ∧
      (q.child = none → edit = .same ∧ input = none)

/-- Which history transport applies to the monitor's modification. -/
inductive AccountRow (h : List Edge) (e : Edge) (c : Call) (q : Attempt) : (Attempt → Attempt) → Prop
  | fork {n f} : c.nr = 57 → c.result = some n → ForkRow e c (monAt installed h) q n f → AccountRow h e c q f
  | kill {n f} : c.nr = 62 → c.result = some n → KillRow e c (monAt installed h) q n f → AccountRow h e c q f
  | wait {n f} : c.nr = 61 → c.result = some n → WaitRow e c (monAt installed h) q n f → AccountRow h e c q f
  | read {n f} : c.nr = 0 → c.result = some n → ReadRow e c (monAt installed h) q n f → AccountRow h e c q f
  | passive (edit : PassiveEdit) : PassiveCall c q → AccountRow h e c q edit.apply

def Classified (h : List Edge) (e : Edge) (c : Call) (i : Nat) (q : Attempt) : Prop :=
  ∃ f input, RowUpdate h e i f input ∧ AccountRow h e c q f ∧
    (c.nr = 3 → OverflowSeen h → f = id ∧ input = none)

private theorem classified_transport {h w e c i q n f nr R} (src : CallSource h w e c i q)
    (arm : MonitorRow nr R) (number : c.nr = nr) (value : c.result = some n)
    (row : R e c (monAt installed h) q n f) (acct : AccountRow h e c q f)
    (diff : nr ≠ 3) : Classified h e c i q := by
  obtain ⟨input, update⟩ := arm src number value row
  exact ⟨f, input, update, acct, fun close _ => (diff (number.symm.trans close)).elim⟩

/-- Dispatch the observed number and result. Both cleanup entries use the same saved arguments
as their ordinary parent counterparts. -/
theorem classify {h w e c i q} (src : CallSource h w e c i q)
    (numbers : PostForkNumbers) (forkSite : ForkSite) (sleepSite : SleepSite) (waitSite : WaitSite)
    (markerSite : MarkerReadSite) (outputSite : OutputReadSite) (sampled : CloseSampled)
    (copyWait : c.nr = 61 → ∀ {tid : Tid}, c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 →
      c.result = some (Int.ofNat tid.val) → ∃ bs, memory e.after pid1 c.args.arg2.toNat 4 = some bs) (copyRead : ReadCopy) (rows : MonitorRows)
    (blockable : c.result = none → c.nr ∈ [0, 61, 230]) : Classified h e c i q := by
  obtain ⟨task, entry, saved, args, _⟩ := saved_of_call src.site src.cs.call src.cs.tid
  cases res : c.result with
  | none =>
    exact ⟨id, none, rows.unmodified src (.blocked res (blockable res)),
      .passive .same (.blocked res (blockable res)), fun _ _ => ⟨rfl,rfl⟩⟩
  | some n =>
    have branches := numbers src.inv saved src.post
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at branches
    rcases branches with read | close | fork | wait | kill | sleep
    · have site := readSiteFacts src.inv src.site src.cs read markerSite outputSite
      by_cases neg : n < 0
      · have acct : AccountRow h e c q id := .passive .same (.readError read res neg)
        by_cases intr : n = -4
        · exact ⟨id,none,rows.unmodified src (.interrupted read (intr ▸ res)),acct,fun nr => by omega⟩
        · exact ⟨id,_,rows.unmodified src (.readError read res neg intr),acct,fun nr => by omega⟩
      · have pos : 0 ≤ n := by omega
        obtain ⟨bs, mem, fits⟩ := copyRead src.inv src.mi src.site src.step src.cs read site res pos
        obtain ⟨f, row⟩ := site.row (monAt installed h) pos mem fits
        exact classified_transport src rows.read read res row (.read read res row) (by decide)
    · have time := sampled src.inv (close ▸ saved) src.post src.cs.active
      obtain ⟨edit,input,update,noChild⟩ := rows.close src close res time
      refine ⟨_,_,update,.passive edit (.close close), fun _ seen => ?_⟩
      obtain ⟨_,⟨_,_,_,active,lookup,_,_,absent,_⟩,_⟩ := src.inv.endpoint.overflow seen
      obtain ⟨_,rfl⟩ := Active.unique src.cs.active ⟨active,lookup⟩
      obtain ⟨rfl,rfl⟩ := noChild absent
      exact ⟨rfl,rfl⟩
    · obtain ⟨_,val,ne⟩ := fork_completed src.inv src.mi src.step src.cs.call src.cs.tid fork
      cases Option.some.inj (val.symm.trans res)
      obtain ⟨f,row⟩ := forkRow_of_site src.inv src.site src.cs fork forkSite ne
      exact classified_transport src rows.fork fork res row (.fork fork res row) (by decide)
    · rcases waitRow_of_status src.inv src.site src.cs wait res waitSite (copyWait wait) with
        ⟨f,row⟩ | ⟨tid,child,arg,flags,pos,ne⟩
      · exact classified_transport src rows.wait wait res row (.wait wait res row) (by decide)
      · exact ⟨id,_,rows.unmodified src (.waitMismatch wait res child arg flags pos ne),
          .passive .same (.waitMismatch wait res child arg flags pos ne),fun nr => by omega⟩
    · obtain ⟨f,row⟩ := killRow_of_site src.inv src.site src.cs kill n
      exact classified_transport src rows.kill kill res row (.kill kill res row) (by decide)
    · obtain ⟨_,_,_,_,_,_,_,_,_,active,phase,time,deadlines,clock,absolute,when⟩ := sleepSite src.inv (sleep ▸ saved)
      obtain ⟨_,rfl⟩ := Active.unique src.cs.active active
      obtain ⟨edit,input,update⟩ := rows.sleep src sleep res phase time deadlines (args ▸ clock) (args ▸ absolute) (args ▸ when)
      exact ⟨_,input,update,.passive edit (.sleep sleep),fun nr => by omega⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
