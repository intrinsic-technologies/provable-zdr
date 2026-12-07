import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsLimitTrace

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack
open Sub.KfFields.ExecLimits

inductive Setter | gid | uid | limit (c : LimitCall)

def setters : List Setter := [.gid,.uid,.limit .stack,.limit .core,.limit .nofile,.limit .addressSpace,.limit .data]

def Setter.kind : Setter → Option Setresid.Kind
  | .gid => some .group | .uid => some .user | .limit _ => none

def Setter.limitValue : Setter → Option (Nat × Nat)
  | .limit c => some (c.resource.toNat,LimitWords.value c) | _ => none

/-- These are exactly the child calls which cannot be skipped by a successful history.
An earlier exec or exit-group cannot hide among the ordinary edges. -/
def Quiet (tid : Tid) (e : Edge) : Prop :=
  ∀ c, e.call = some c → c.tid = tid → c.nr ∉ [119,117,302,59,231]

def Measured (tid : Tid) (e : Edge) : Setter → Prop
  | .gid => ZeroSetter tid .group e
  | .uid => ZeroSetter tid .user e
  | .limit c => (∃ raw, e.call = some ⟨tid,302,raw,some 0⟩) ∧
    Sub.KfFields.ExecLimits.Site tid e (c.resource.toNat,LimitWords.value c)

/-- Each marked event retains its actual edge. All intervening events have a
checkable reason they cannot supply any of this child's seven setters. -/
inductive Seen (tid : Tid) : List Edge → List Setter → Prop where
  | nil : Seen tid [] []
  | quiet {xs ks e} : Seen tid xs ks → Quiet tid e → Seen tid (xs ++ [e]) ks
  | mark {xs ks e k} : Seen tid xs ks → Measured tid e k → Seen tid (xs ++ [e]) (ks ++ [k])

private theorem Quiet.noLimit {tid e} (ordinary : Quiet tid e) : isSetter tid e = false := by
  cases eq : e.call with
  | none => simp [isSetter,eq]
  | some c =>
    by_cases who : c.tid = tid
    · have nr : c.nr ≠ 302 := fun yes => ordinary c eq who (by simp [yes])
      simp [isSetter,eq,who,nr]
    · simp [isSetter,eq,who]

private theorem limit_snoc {tid xs vals} (rows : SiteRows tid xs vals) {e v} (last : Sub.KfFields.ExecLimits.Site tid e v) :
    SiteRows tid (xs ++ [e]) (vals ++ [v]) := by
  induction rows with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

theorem Seen.limitRows {tid xs ks} (seen : Seen tid xs ks) :
    SiteRows tid (xs.filter (isSetter tid)) (ks.filterMap Setter.limitValue) := by
  induction seen with
  | nil => exact .nil
  | quiet _ q ih => simpa [List.filter_append,q.noLimit] using ih
  | @mark xs ks e k _ hit ih =>
    cases k with
    | gid | uid =>
      obtain ⟨_,raw,_,eq⟩ := hit
      simpa [List.filter_append,List.filterMap_append,List.filterMap_cons,Setter.limitValue,isSetter,eq,setresNumber] using ih
    | limit c =>
      obtain ⟨⟨raw,eq⟩,site⟩ := hit
      have keep : isSetter tid e = true := by simp [isSetter,eq]
      simpa [List.filter_append,List.filterMap_append,List.filterMap_cons,Setter.limitValue,keep] using limit_snoc ih site

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack

private def concerns (tid : Tid) (e : Edge) : Bool :=
  e.call.any fun c => c.tid == tid && [117,119,59,231].contains c.nr

private theorem quiet_concerns {e tid} (quiet : Quiet tid e) : concerns tid e = false := by
  cases found : e.call with
  | none => simp [concerns,found]
  | some c =>
    by_cases who : c.tid = tid
    · have miss := quiet c found who
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
      simp [concerns,found,who,miss.1,miss.2.1,miss.2.2.2.1,miss.2.2.2.2]
    · simp [concerns,found,who]

private inductive ChangesIds (tid : Tid) : List Edge → List Setresid.Kind → Prop where
  | nil : ChangesIds tid [] []
  | cons {e k xs ks} : ZeroSetter tid k e → ChangesIds tid xs ks → ChangesIds tid (e :: xs) (k :: ks)

private theorem ChangesIds.snoc {tid xs ks} (prev : ChangesIds tid xs ks) {e k} (hit : ZeroSetter tid k e) :
    ChangesIds tid (xs ++ [e]) (ks ++ [k]) := by
  induction prev with
  | nil => exact .cons hit .nil
  | cons head _ ih => exact .cons head ih

private theorem idRows {tid xs ks} (hist : Seen tid xs ks) :
    ChangesIds tid (xs.filter (concerns tid)) (ks.filterMap Setter.kind) := by
  induction hist with
  | nil => exact .nil
  | quiet _ q ih => simpa [List.filter_append,quiet_concerns q] using ih
  | @mark xs ks e k _ hit ih =>
    cases k with
    | gid | uid =>
      have last := ih.snoc hit
      obtain ⟨_,raw,_,eq⟩ := hit
      simpa [List.filter_append,List.filterMap_append,List.filterMap_cons,Setter.kind,concerns,eq,setresNumber] using last
    | limit c =>
      obtain ⟨⟨raw,eq⟩,_⟩ := hit
      simpa [List.filter_append,List.filterMap_append,List.filterMap_cons,Setter.kind,concerns,eq] using ih

theorem Seen.drops {tid xs} (seen : Seen tid xs setters) : OrderedDrops tid xs := by
  have rows := idRows seen
  change ChangesIds tid (xs.filter (concerns tid)) [.group,.user] at rows
  generalize listEq : xs.filter (concerns tid) = filtered at rows
  cases rows with
  | @cons g _ _ _ group rest =>
    cases rest with
    | @cons u _ _ _ user finalRows =>
      cases finalRows
      obtain ⟨early,afterG,whole,q0,_,rest⟩ := List.filter_eq_cons_iff.mp listEq
      obtain ⟨middle,late,parts,q1,_,tailEq⟩ := List.filter_eq_cons_iff.mp rest
      have q2 := List.filter_eq_nil_iff.mp tailEq
      refine ⟨early,g,middle,u,late,by rw [whole,parts],group,user,?_⟩
      intro e mem _ _ c found who interested
      have no : ¬ concerns tid e := by
        rcases List.mem_append.mp mem with m | m
        · rcases List.mem_append.mp m with m | m
          · exact q0 _ m
          · exact q1 _ m
        · exact q2 _ m
      apply no
      simpa [concerns,found,who] using interested

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86Proofs

/-- The eight post-dup CALLs, including the final exec. -/
abbrev Index := Fin 8

def callPc (k : Index) : Nat :=
  #[0x4044cd,0x4044ed,0x404520,0x404553,0x404586,0x4045bb,0x4045f0,0x4046ae][k.val]

def service (k : Index) : ChildService :=
  #[ChildService.gid,.uid,.limit,.limit,.limit,.limit,.limit,.exec][k.val]

inductive Place
  | before (n : Nat)
  | test (n : Nat)
  | branch (n : Nat)
  | wrapper (svc : ChildService)
  | past
  deriving DecidableEq

/-- Number of successful replies required on entry to each main-body block.
The TEST and JS sites delay the extra requirement until the sign check passes. -/
def place (pc : Nat) : Place :=
  match [ChildService.gid,.uid,.limit,.exec].find? (fun svc => svc.wrapper.pcs.contains pc) with
  | some svc => .wrapper svc
  | none =>
    match pc with
    | 0x4044d2 => .test 1 | 0x4044d5 => .branch 1
    | 0x4044f2 => .test 2 | 0x4044f5 => .branch 2
    | 0x404525 => .test 3 | 0x404528 => .branch 3
    | 0x404558 => .test 4 | 0x40455b => .branch 4
    | 0x40458b => .test 5 | 0x40458e => .branch 5
    | 0x4045c0 => .test 6 | 0x4045c3 => .branch 6
    | 0x4045f5 => .test 7 | 0x4045f8 => .branch 7
    | _ =>
      if pc ≥ 0x4046b3 then .past else if pc ≥ 0x4045fe then .before 7
      else if pc ≥ 0x4045c9 then .before 6 else if pc ≥ 0x404594 then .before 5
      else if pc ≥ 0x404561 then .before 4 else if pc ≥ 0x40452e then .before 3
      else if pc ≥ 0x4044fb then .before 2 else if pc ≥ 0x4044db then .before 1 else .before 0

abbrev Good (tid : Tid) (xs : List Edge) (n : Nat) := Seen tid xs (setters.take n)

def After (tid : Tid) (xs : List Edge) (k : Index) (r : Resume) : Prop :=
  k.val < 7 → (r.ctx.get .rax).msb = false → Good tid xs (k.val + 1)

def Word (s : KernelState) (tid : Tid) (k : Index) :=
  taskBytes s tid 0x4479c8 (leBytes 8 (callPc k + 5))

def At (s : KernelState) (tid : Tid) (xs : List Edge) (r : Resume) : Place → Prop
  | .before n => Good tid xs n
  | .test n => (r.ctx.get .rax).msb = false → Good tid xs n
  | .branch n => (StatusFlags.ofRFLAGS r.ctx.RFLAGS).SF = false → Good tid xs n
  | .past => True
  | .wrapper svc => ∃ k, service k = svc ∧ Word s tid k ∧
      (if r.pc = svc.wrapper.sys + 2 ∧ r.pending = false then After tid xs k r else Good tid xs k.val)

def Positions (s : KernelState) (tid : Tid) (xs : List Edge) :=
  ∀ r, taskResume? s tid = some r → At s tid xs r (place r.pc)

theorem At.quiet {s tid xs r pos e} (before : At s tid xs r pos) (q : Quiet tid e) :
    At s tid (xs ++ [e]) r pos := by
  cases pos with
  | before => exact Seen.quiet before q
  | test | branch => exact fun h => Seen.quiet (before h) q
  | past => trivial
  | wrapper svc =>
    obtain ⟨k,svcEq,word,record⟩ := before
    refine ⟨k,svcEq,word,?_⟩
    by_cases phase : r.pc = svc.wrapper.sys + 2 ∧ r.pending = false
    · rw [if_pos phase] at record ⊢
      exact fun lt sign => Seen.quiet (record lt sign) q
    · rw [if_neg phase] at record ⊢
      exact Seen.quiet record q

theorem At.reads {s u tid xs r pos} (old : At s tid xs r pos) (same : ∀ a, taskByte u tid a = taskByte s tid a) :
    At u tid xs r pos := by
  cases pos with
  | before | test | branch | past => exact old
  | wrapper svc => obtain ⟨k,kind,word,log⟩ := old; exact ⟨k,kind,LimitWords.bytes_transfer same word,log⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

private def follows : Place → Place → Bool
  | .before n,.before m | .test n,.branch m => n == m
  | .past,.past => true
  | _,_ => false

private theorem fall_table {addr site} (found : postBody? addr = some site) :
    follows (place addr) (place (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat) = true := by
  unfold postBody? at found
  split at found <;> cases found <;> rfl

private theorem test_sign {s u : KernelState} {i : StepInputs} {addr site n}
    (found : postBody? addr = some site) (effect : (site.row.effect (attemptState s i.bits)).Holds s u)
    (test : place addr = .test n) : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb := by
  have sign (bits : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb) :
      (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb := by simpa using bits
  unfold postBody? at found
  split at found <;> cases found
  all_goals first
    | exact sign effect.flags.2.2.2.2.1
    | change Place.before _ = .test _ at test; cases test
    | change Place.past = .test _ at test; cases test

/-- At all seven TEST instructions the sign flag records the value returned
by the wrapper. Ordinary instructions preserve the required history length. -/
theorem body_position {s u tid p i es addr site xs} (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (old : Positions s tid xs) (pc : s.RIP.toNat = addr) (found : postBody? addr = some site)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  have access := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) found path ref pc
  obtain ⟨_,ran,_,ip,eff,written,_⟩ := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have seen := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at seen
  rw [pc] at seen
  have next := fall_table found
  have view := live_frame ref (written.trans (CallSetup.applyWrites_byteStores _ _))
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  rw [ip]
  cases a : place addr <;> cases b : place (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat <;>
    simp only [a,b,follows,beq_iff_eq] at next <;> try contradiction
  · rw [a] at seen
    subst_vars; exact seen
  · subst_vars
    rw [a] at seen
    intro sf
    exact seen ((test_sign found eff a).symm.trans sf)
  · trivial

private theorem jump_targets {addr site} (found : postJump? addr = some site) : place (site.form.target addr).toNat = .past := by
  unfold postJump? at found; split at found <;> cases found <;> rfl

private theorem jump_fall {addr site} (found : postJump? addr = some site) (s : KernelState)
    (notTaken : jumpTaken s site.form = false) :
    ∃ n, place addr.toNat = .branch n ∧ place (addr + BitVec.ofNat 64 site.form.length).toNat = .before n ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).SF = false := by
  unfold postJump? at found
  split at found <;> cases found <;> first | exact ⟨_,rfl,rfl,notTaken⟩ | cases notTaken

theorem jump_position {s u tid i es site xs} (path : PathState s tid) (ref : KernelData.UserExecution s.external tid)
    (old : Positions s tid xs) (found : postJump? s.RIP = some site)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨_,ran,_,same,_,ip⟩ := region_jump site.form ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) rfl site.checked
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  rw [ip]
  cases take : jumpTaken s site.form with
  | true => simp only [ite_true,jump_targets found]; trivial
  | false =>
    obtain ⟨n,source,target,ok⟩ := jump_fall found s take
    simp only [Bool.false_eq_true,ite_false,target]
    have before := old _ (resume_live ref)
    change At s tid xs (live s) (place s.RIP.toNat) at before
    rw [source] at before
    exact before ok

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup

private theorem call_table {addr site} (found : postCall? addr = some site) :
    ∃ k : Index, addr.toNat = callPc k ∧ place addr.toNat = .before k.val ∧
      place site.entry.toNat = .wrapper (service k) ∧ site.entry.toNat ≠ (service k).wrapper.sys + 2 := by
  unfold postCall? at found
  split at found <;> cases found
  all_goals first
    | exact ⟨0,rfl,rfl,rfl,by decide⟩
    | exact ⟨1,rfl,rfl,rfl,by decide⟩
    | exact ⟨2,rfl,rfl,rfl,by decide⟩
    | exact ⟨3,rfl,rfl,rfl,by decide⟩
    | exact ⟨4,rfl,rfl,rfl,by decide⟩
    | exact ⟨5,rfl,rfl,rfl,by decide⟩
    | exact ⟨6,rfl,rfl,rfl,by decide⟩
    | exact ⟨7,rfl,rfl,rfl,by decide⟩

theorem call_position {s u tid p i es xs site} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (facts : PreExecRunFacts s tid p)
    (old : Positions s tid xs) (found : postCall? s.RIP = some site)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨k,atCall,source,dest,entry⟩ := call_table found
  obtain ⟨low,write⟩ := facts.post.push (Option.isSome_of_eq_some found)
  obtain ⟨_,ran,target,sp,put,_,bytes,_⟩ := child_call_rel32 ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) rfl
    site.text site.allowed (site.target ▸ site.low) low write
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have ip := target.trans site.target
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (s.RIP + 5)
  have inner : ¬ s.RIP.toNat < 0x401000 := atCall ▸
    (by decide +kernel : ∀ j : Index, ¬ callPc j < 0x401000) k
  have push : pushAddr s = 0x4479c8 := by rw [pushAddr,path.stack_at ref,setupSp,ite_eq_right inner]; rfl
  have repr : (BitVec.add s.RIP 5).toNat = callPc k + 5 := by
    refine (BitVec.toNat_add s.RIP (5 : BitVec 64)).trans ?_
    rw [atCall]
    exact Nat.mod_eq_of_lt ((by decide +kernel : ∀ j : Index, callPc j + 5 < 2^64) k)
  change taskBytes u tid (stackPtr u).toNat (leBytes 8 (BitVec.add s.RIP 5).toNat) at bytes
  rw [sp,push,repr] at bytes
  have seen := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at seen
  rw [source] at seen
  intro r shown
  cases Option.some.inj ((live_frame ref (put.trans back)).symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  rw [ip,dest]
  exact ⟨k,rfl,bytes,by rw [ite_eq_right (fun h => entry ((congrArg BitVec.toNat ip).symm.trans h.1))]; exact seen⟩

theorem wrapper_ret_place (svc : ChildService) (post : svc.region = .post) :
    place (svc.wrapper.sys + 2) = .wrapper svc := by cases svc <;> first | rfl | cases post

theorem ret_position {s u tid i es xs} (svc : ChildService) (post : svc.region = .post)
    (path : PathState s tid) (ref : KernelData.UserExecution s.external tid) (old : Positions s tid xs)
    (pc : s.RIP.toNat = svc.wrapper.sys + 2) (step : Engine.step P s (.run i) = .next u es) :
    Positions u tid xs := by
  have before := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at before
  rw [pc,wrapper_ret_place svc post] at before
  obtain ⟨k,_,word,after_⟩ := before
  rw [ite_eq_left ⟨pc,rfl⟩] at after_
  have inner : s.RIP.toNat < 0x401000 := by rw [pc]; cases svc <;> decide
  have sp : stackPtr s = 0x4479c8 := by rw [path.stack_at ref,setupSp,ite_eq_left inner]
  obtain ⟨_,run,ip,_⟩ := post_ret_exact svc ((by decide +kernel : ∀ j : Index, callPc j + 5 ∈ postPcs) k)
    (by rw [sp]; exact word) ref (user_execution_lookup ref) (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
    i (path.cpu.ready ref i) pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  obtain ⟨_,_,_,_,same,rax⟩ := setup_return svc path ref pc step
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  rw [ip,(by decide +kernel : ∀ j : Index, place (callPc j + 5) = if j.val < 7 then .test (j.val + 1) else .past) k]
  split
  · rename_i lt
    exact fun ok => after_ lt ((congrArg BitVec.msb rax).symm.trans ok)
  · trivial

theorem arm_position {s u tid p j i es xs} (path : PathState s tid) (ref : KernelData.UserExecution s.external tid)
    (held : Holds rules tid p (.setup j) s) (facts : PreExecRunFacts s tid p)
    (old : Positions s tid xs) (loc : ∃ row ∈ armRows, row.1 = s.RIP.toNat)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨_,_,ran,_,_,_,dest⟩ := fork_dup_run_position held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i)
    (fun pc => ⟨(path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2,facts.dupNumber pc⟩)
    facts.flagWrite facts.dupPush facts.dupFailure loc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  obtain ⟨row,mem,pc⟩ := loc
  have before := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at before
  rw [←pc,(by decide +kernel : ∀ row ∈ armRows, place row.1 = .before 0) _ mem] at before
  intro r shown
  rcases (by decide +kernel : ∀ a ∈ forkDestinations, place a = .before 0 ∨ place a = .past) _ (dest _ shown) with h | h
  · rw [h]; exact before
  · rw [h]; trivial

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
