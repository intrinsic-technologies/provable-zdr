import ProvableZdr.Gate.Contracts.Wire.ActiveAttempt
import ProvableZdr.Gate.Contracts.Wire.PacketAttempts
import ProvableZdr.Gate.Contracts.Wire.Terminal
import ProvableZdr.Gate.Contracts.Wire.AttestSent

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser ProvableZdr.Gate.Contracts.Attempt

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

private theorem no_start {s f next rx old} (record : SendRecord s rx f next old) {k j} :
    next ≠ .starting k j := by
  rintro rfl
  exact record

private theorem sent_no_start {s : Session} {f next} (phase : s.phase = .sending f next)
    (short : s.pending.size < 8) (noStart : ∀ k j, next ≠ .starting k j) (full : Bool) :
    ∀ k j, (step s (.sent full)).phase ≠ .starting k j := by
  by_cases good : full = true ∧ next ≠ .paused
  · rw [good.1,full_send_phase phase short good.2]
    exact noStart
  · rw [terminal_send_phase _ phase (by cases full <;> simp_all)]
    exact fun _ _ => by intro bad; cases bad

private theorem fed_public {a : Monitor} {f next} (phase : a.session.phase = .sending f next)
    (nr : f.kind ≠ 0x82) (full : Bool) (noStart : ∀ k j, (step a.session (.sent full)).phase ≠ .starting k j) :
    (Feed a (.sent full)).valid = a.valid ∧ (Feed a (.sent full)).attempts = a.attempts := by
  rw [feed_def]
  cases post : (step a.session (.sent full)).phase <;>
    first | exact (noStart _ _ post).elim | simp [phase,nr,post,Id.run,pure]

private theorem fed_reply {a : Monitor} {f next i} (phase : a.session.phase = .sending f next)
    (rep : f.kind = 0x82) (act : a.active = some i) (full : Bool)
    (noStart : ∀ k j, (step a.session (.sent full)).phase ≠ .starting k j) :
    (Feed a (.sent full)).valid = a.valid ∧ (Feed a (.sent full)).attempts =
      a.attempts.modify i (fun q => {q with finishAt := some a.pos}) := by
  rw [feed_def]
  cases post : (step a.session (.sent full)).phase <;>
    first | exact (noStart _ _ post).elim | simp [phase,rep,post,Id.run,pure,modifyAttempt_def,act]

private theorem monitor_position (m : Model) (h : List Edge) : (monAt m h).pos = h.length := by
  have fold (es : List Edge) (a : Monitor) :
      (es.foldl (fun b e => {observe m b e with pos := b.pos+1}) a).pos = a.pos+es.length := by
    induction es generalizing a with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons,ih,List.length_cons]
      dsimp only
      omega
  unfold monAt monitor
  rw [fold]
  exact Nat.zero_add _

/-- A returning write accounts for its exact accepted prefix and closes the
active REP at the position of the returning edge. The source child window
therefore has exactly the same edges before and after setting its finish. -/
theorem returning_packet_monitor {h e c w pre issued old ch f next b j stop bs}
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (result : c.result = some (Int.ofNat stop)) (packet : e.events = [.socketOutput ch.socket (.stream bs)])
    (silent : installed.nsm.observe e = ([],[])) (running : (monAt installed h).terminalKill = false)
    (short : (monAt installed h).session.pending.size < 8)
    (grew : (monAt installed h).sentBytes < stop) (bound : stop ≤ f.encode.size)
    (copy : octets bs = f.encode.extract (monAt installed h).sentBytes stop) :
    (monAt installed (h ++ [e])).valid = (monAt installed h).valid ∧ PacketAttemptWindows (history h) (history (h ++ [e])) := by
  let a := monAt installed h
  let full := stop == f.encode.size
  let accepted := acceptBytes a (f.encode.extract a.sentBytes stop)
  obtain ⟨file,fd,sid,peer⟩ := p.fd.2.2
  have target : file.target = .socket ch.socket := by
    cases ft : file.target <;> simp [installed,vsockAPI,ft] at sid
    rw [sid]
  have events : e.events.filterMap installed.vsock.output = [.stream ch.socket (octets bs)] := by rw [packet]; rfl
  have done : ((Int.ofNat stop) == Int.ofNat f.encode.size) = full := by
    by_cases eq : stop = f.encode.size
    · simp [full,eq]
    · have ne : Int.ofNat stop ≠ Int.ofNat f.encode.size := fun same => eq (Int.ofNat.inj same)
      exact (beq_eq_false_iff_ne.mpr ne).trans (beq_eq_false_iff_ne.mpr eq).symm
  have equalCount : (!full || (stop == f.encode.size)) = true := by simp [full]
  have noStart := sent_no_start p.phase short (fun _ _ => no_start p.record) full
  have observeEq (phase : accepted.session.phase = .sending f next) (count : accepted.sentBytes = stop) :
      observe installed a e = Feed accepted (.sent full) := by
    have emit : acceptBytes a (octets bs) = accepted := by rw [copy]
    have live : a.terminalKill = false := running
    have ok : (!full || (accepted.sentBytes == f.encode.size)) = true := by simpa only [count] using equalCount
    change ((stop : Int) == (f.encode.size : Int)) = full at done
    simp [observe,call,pid,write,result,fd,target,sid,peer,events,silent,live,emit,phase,
      Id.run,bind,pure,forIn,Int.ofNat_eq_natCast,done,ok]
  have postEq (obs : observe installed a e = Feed accepted (.sent full)) :
      monAt installed (h ++ [e]) = {Feed accepted (.sent full) with pos := a.pos+1} := by
    simp only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change {observe installed a e with pos := a.pos+1} = _
    rw [obs]
  by_cases rep : f.kind = 0x82
  · obtain ⟨i,q,active,index,prior⟩ := p.replyAttempt rep
    have acceptedEq := accept_reply_update p.phase rep active index prior grew bound
    change accepted = _ at acceptedEq
    obtain ⟨valid,array⟩ := fed_reply (a := accepted) (f := f) (next := next) (i := i) (by rw [acceptedEq]; exact p.phase) rep (by rw [acceptedEq]; exact active) full
      (by rw [acceptedEq]; exact noStart)
    have obs := observeEq (by rw [acceptedEq]; exact p.phase) (by rw [acceptedEq])
    have post := postEq obs
    refine ⟨by rw [post]; exact valid.trans (by rw [acceptedEq]),?_⟩
    intro n fresh pos
    change (monAt installed (h ++ [e])).attempts[n]? = some fresh at pos
    rw [post] at pos
    change (Feed accepted (.sent full)).attempts[n]? = some fresh at pos
    rw [array,acceptedEq] at pos
    by_cases eq : i = n
    · subst n
      simp only [Array.getElem?_modify,↓reduceIte,index,Option.map_some,Option.some.injEq] at pos
      subst fresh
      refine ⟨q,_,_,index,rfl,?_⟩
      have openAt := active_attempt_unfinished installed (history h) active index
      simp [attemptEdges,openAt,monitor_position]
    · simp [Array.getElem?_modify,eq] at pos
      exact ⟨fresh,fresh.emittedReply,fresh.finishAt,pos,rfl,rfl⟩
  · have acceptedEq := accept_public p.phase rep (Nat.le_of_lt grew) bound
    change accepted = _ at acceptedEq
    obtain ⟨valid,array⟩ := fed_public (a := accepted) (f := f) (next := next) (by rw [acceptedEq]; exact p.phase) rep full (by rw [acceptedEq]; exact noStart)
    have obs := observeEq (by rw [acceptedEq]; exact p.phase) (by rw [acceptedEq])
    have post := postEq obs
    refine ⟨by rw [post]; exact valid.trans (by rw [acceptedEq]),?_⟩
    intro n q pos
    have stable : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts := by
      rw [post]; exact array.trans (by rw [acceptedEq])
    exact ⟨q,q.emittedReply,q.finishAt,stable ▸ pos,rfl,rfl⟩

/-- An empty error return truncates the session. When a REP finishes this
way the active attempt ends at this edge and retains every previously emitted byte. -/
theorem returning_empty_monitor {h e c w pre issued old ch f next b j ret}
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (result : c.result = some ret) (short : ret < Int.ofNat f.encode.size)
    (empty : e.events = []) (silent : installed.nsm.observe e = ([],[])) :
    (monAt installed (h ++ [e])).valid = (monAt installed h).valid ∧
      PacketAttemptWindows (history h) (history (h ++ [e])) := by
  let a := monAt installed h
  obtain ⟨file,fd,sid,peer⟩ := p.fd.2.2
  have target : file.target = .socket ch.socket := by
    cases ft : file.target <;> simp [installed,vsockAPI,ft] at sid
    rw [sid]
  have ops : e.events.filterMap installed.vsock.output = [] := by rw [empty]; rfl
  have unequal : (ret == (f.encode.size : Int)) = false := beq_eq_false_iff_ne.mpr (Int.ne_of_lt short)
  have sent : observe installed a e = Feed a (.sent false) := by
    have phase : a.session.phase = .sending f next := p.phase
    simp [observe,call,pid,write,result,fd,target,peer,ops,silent,phase,unequal,Id.run,bind,pure,forIn]
  have post : monAt installed (h ++ [e]) = {Feed a (.sent false) with pos := a.pos+1} := by
    simp only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change {observe installed a e with pos := a.pos+1} = _
    rw [sent]
  have noStart (k i) : (step a.session (.sent false)).phase ≠ .starting k i := by
    rw [(short_write a.session p.phase).1]; intro eq; contradiction
  by_cases rep : f.kind = 0x82
  · obtain ⟨i,q,active,index,_⟩ := p.replyAttempt rep
    obtain ⟨valid,array⟩ := fed_reply p.phase rep active false noStart
    refine ⟨by rw [post]; exact valid,?_⟩
    intro n fresh pos
    change (monAt installed (h ++ [e])).attempts[n]? = some fresh at pos
    rw [post] at pos
    change (Feed a (.sent false)).attempts[n]? = some fresh at pos
    rw [array] at pos
    by_cases eq : i = n
    · subst n
      simp only [Array.getElem?_modify,↓reduceIte,index,Option.map_some,Option.some.injEq] at pos
      subst fresh
      refine ⟨q,q.emittedReply,_,index,rfl,?_⟩
      have prior := active_attempt_unfinished installed (history h) active index
      simp [attemptEdges,prior,a,monitor_position]
    · simp [Array.getElem?_modify,eq] at pos
      exact ⟨fresh,fresh.emittedReply,fresh.finishAt,pos,rfl,rfl⟩
  · obtain ⟨valid,array⟩ := fed_public p.phase rep false noStart
    refine ⟨by rw [post]; exact valid,?_⟩
    intro n q pos
    have stable : (monAt installed (h ++ [e])).attempts = a.attempts := by rw [post]; exact array
    exact ⟨q,q.emittedReply,q.finishAt,stable ▸ pos,rfl,rfl⟩

end ProvableZdr.Gate.Contracts.Wire
