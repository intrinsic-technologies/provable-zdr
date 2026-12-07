import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Cases
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch

private theorem CallSource.silent {h w e c i q} (s : CallSource h w e c i q) : Silent h e c i q :=
  ⟨s.cs,s.quiet,s.log⟩

private theorem updated {h w e c i q f input terminal} (src : CallSource h w e c i q)
    (out : Pid1OpenSites.Launch.Outcome h e i f input terminal) (allowed : ∀ x, input = some x → LaunchInput x) :
    RowUpdate h e i f input :=
  ⟨out.valid.trans src.inv.endpoint.monitor,out.attempts,by rw [out]; rfl,out.active,out.truncateAttempted,allowed⟩

private theorem no_input {x : Input} (h : (none : Option Input) = some x) : LaunchInput x := nomatch h

private theorem one_input {x : Input} (kind : LaunchInput x) {y : Input} (h : some x = some y) : LaunchInput y :=
  Option.some.inj h ▸ kind

/-- Slice A's forward monitor equations, specialized to every post-fork row and to the
source invariant's accepted monitor. -/
theorem monitorRows (marker : MarkerReadSite) (output : OutputReadSite) : MonitorRows := by
  constructor
  · intro h w e c i q n f src nr res row
    exact ⟨_,updated src (fork_outcome src.silent nr res row) (fun _ => one_input (.forkResult _))⟩
  · intro h w e c i q n f src nr res row
    refine ⟨_,updated src (kill_outcome src.silent nr res row) ?_⟩
    split
    · exact fun _ => one_input .fatal
    · exact fun _ => no_input
  · intro h w e c i q n f src nr res row
    refine ⟨_,updated src (wait_outcome src.silent nr res row) ?_⟩
    split
    · exact fun _ => one_input .waitError
    · exact fun _ => no_input
  · intro h w e c i q n f src nr res row
    cases row with
    | marker read atIdx unread small => exact ⟨_,updated src (marker_read_outcome src.silent nr res read atIdx unread small) (fun _ => no_input)⟩
    | output read atIdx undrained marked pos => exact ⟨_,updated src (output_read_outcome src.silent nr res read atIdx undrained marked pos) (fun _ => no_input)⟩
    | eof read atIdx undrained marked zero killed code =>
      obtain ⟨st,waited⟩ := Option.isSome_iff_exists.mp read.waited
      exact ⟨_,updated src (eof_read_outcome src.silent nr res read atIdx undrained marked zero killed code waited)
        (fun _ => one_input (.engine _ _ _))⟩
  · intro h w e c i q input src arm
    cases arm with
    | blocked res mem =>
      have allowed : c.nr ∈ [0,3,57,61,230,293] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
        omega
      exact updated src (pending_outcome src.silent allowed res) (fun _ => no_input)
    | interrupted nr res =>
      obtain ⟨_,_,hit,kind⟩ := (readSiteFacts src.inv src.site src.cs nr marker output).file
      exact updated src (read_interrupted_outcome src.silent nr res hit kind rfl) (fun _ => no_input)
    | readError nr res neg other =>
      obtain ⟨_,_,hit,kind⟩ := (readSiteFacts src.inv src.site src.cs nr marker output).file
      exact updated src (read_failed_outcome src.silent nr res hit kind neg other) (fun _ => one_input .fatal)
    | waitMismatch nr res child arg flags pos ne =>
      exact updated src (wait_mismatch_outcome src.silent nr res pos child (fun eq => ne eq.1))
        (fun _ => one_input .fatal)
  · intro h w e c i q n t k r keys j k' r' src nr res ph sampled deadlines clock abs time
    have check : SleepCheck (monAt installed h) e c q k :=
      ⟨⟨_,_,_,_,ph⟩,⟨_,_,sampled,deadlines⟩,clock,abs,time⟩
    by_cases intr : n = -4
    · exact ⟨.same,_,updated src (sleep_interrupted_outcome src.silent nr res check intr) (fun _ => no_input)⟩
    · by_cases woke : n = 0
      · exact ⟨.slept,_,updated src (sleep_woken_outcome src.silent nr res check woke) (fun _ => one_input (.wake _))⟩
      · exact ⟨.cleanup,_,updated src (sleep_failed_outcome src.silent nr res check woke intr) (fun _ => one_input .fatal)⟩
  · intro h w e c i q n src nr res time
    by_cases empty : q.child = none
    · exact ⟨.same,_,updated src (close_childless_outcome src.silent nr res time empty) (fun _ => no_input),fun _ => ⟨rfl,rfl⟩⟩
    · rcases close_sampled_outcome src.silent nr res time with keep | fail
      · exact ⟨.same,_,updated src keep (fun _ => no_input),fun _ => ⟨rfl,rfl⟩⟩
      · exact ⟨.cleanup,_,updated src fail (fun _ => one_input .fatal),fun none_ => (empty none_).elim⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
