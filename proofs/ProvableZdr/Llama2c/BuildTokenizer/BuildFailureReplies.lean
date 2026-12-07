import ProvableZdr.Llama2c.BuildTokenizer.BuildReadReplies
import ProvableZdr.Llama2c.BuildTokenizer.BuildNullRead

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- Every null-destination callback that returns or reaches the last-byte
    store records exactly the permitted read or readv of this activation. -/
theorem nullLoggedReplies {a tid log raw m} (h : NullCallback.Logged a tid log raw m) : SafeLog log := by
  obtain ⟨before,answers,out,file,rfl,_,_,made,_⟩ := h
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  by_cases one : word a.caller.args 2=1
  · rw [ite_eq_left one] at made
    exact syscallReply made (fun _ allowed => by rw [show (0:BitVec 64).toNat=0 by decide]; simpa only [ite_eq_left one] using allowed.2.2.2) (by decide)
  · rw [ite_eq_right one] at made
    exact syscallReply made (fun _ allowed => by rw [show (19:BitVec 64).toNat=19 by decide]; simpa only [ite_eq_right one] using allowed.2.2.2) (by decide)

theorem nullShortReplies {c o log} (post : FreadNull.spec.post c o log) : SafeLog log := by
  cases post.2.2.2.2 with
  | sticky => exact fun _ h => (List.not_mem_nil h).elim
  | callback _ result _ =>
    obtain ⟨_,_,_,_,_,_,logged,_⟩ := result
    exact nullLoggedReplies logged

theorem nullFaultReplies {K c tid u log} (post : FreadNull.spec.fault K c tid u log) : SafeLog log := by
  change (if _ then _ else _) at post
  split at post
  · obtain ⟨_,_,_,_,_,logged,_⟩ := post
    exact nullLoggedReplies logged
  · obtain ⟨rfl,_⟩ := post
    exact fun _ h => (List.not_mem_nil h).elim

theorem writevReplies {a o log} (p : WriteRequest.Post a o log) : SafeLog log := by
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,made,_⟩ := p
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  exact syscallReply made (fun _ allowed => allowed.2.2.2) (by decide)

theorem writerReplies {first a o log} (p : WriterCase.post first a o log) : SafeLog log := by
  cases first with
  | false => exact writevReplies p
  | true =>
    obtain ⟨_,before,answers,_,_,_,_,_,_,_,rfl,made,_,_,write,_⟩ := p
    intro r hr
    rcases List.mem_cons.mp hr with rfl|tail
    · exact syscallReply made (fun _ allowed => allowed.2.2.2) (by decide)
    · exact writevReplies write _ tail

/-- The linked twelve-byte fwrite diagnostic contributes the history of its
    actual writer. Both the failure and the positive return preserve it. -/
theorem shortMessageReplies {session v m tail} (reported : Reported .short session v m tail) : SafeLog tail := by
  obtain ⟨_,ctx,_,_,_,post⟩ := reported
  obtain ⟨_,_,_,_,_,core,_⟩ := post
  obtain ⟨_,_,_,_,_,_,writer⟩ := core
  exact writerReplies writer

theorem nullEndReplies {K tid f session v m rs u} (stop : NullReadEnd K tid f session v m rs u) : SafeLog rs := by
  cases stop with
  | fault _ _ _ _ _ site => exact nullFaultReplies site
  | exit _ _ _ _ _ _ _ short _ reported _ => exact safeAppend (nullShortReplies short) (shortMessageReplies reported)

theorem shortHistory {prior c o rs session x tail} (past : SafeLog prior) (post : Fread.regularSpec.post c o rs)
    (reported : Reported .short session x o.store tail) : SafeLog (prior++(rs++tail)) :=
  safeAppend past (safeAppend (readReplies post) (shortMessageReplies reported))

end ProvableZdr.Llama2c.BuildTokenizer.Build
