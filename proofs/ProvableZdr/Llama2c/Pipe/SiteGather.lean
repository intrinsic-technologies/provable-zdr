import ProvableZdr.Llama2c.Pipe.VectorBounds
import ProvableZdr.Llama2c.Pipe.Range

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files Spec Spec.Llama2c Composition

private theorem readable_site {s : KernelState} {sp} (bs : List UserBuffer)
    (access : PipeAccess s sp .read bs (bs.map (·.length)).sum) :
    ∀ b ∈ bs, ReadableSegment s.external sp b := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    have ⟨head,tail⟩ := access
    have take : min a.length ((List.map (·.length) (a::bs)).sum) = a.length := by simp
    rw [take] at head tail
    have next := ih (by simpa using tail)
    intro b belongs
    rcases List.mem_cons.mp belongs with rfl | mem
    · exact head
    · exact next _ mem

private theorem segment_eq {k sp b} (mapped : ReadableSegment k sp b) :
    segmentBytes k sp b = (sp.readPrefix k.backing .read b.address b.length).bytes := by
  by_cases z : b.length = 0
  · simp only [segmentBytes,z]; rfl
  · obtain ⟨range,full⟩ := mapped z
    have same := copy_bytes range full
    simpa [AddressSpace.readBytes,full,guard,segmentBytes] using same

/-- The physically gathered bytes match the request observer for any fast musl vector or scalar.
The segment count excludes empty entries when interpreting a fault selector. -/
theorem site_gather {l s e} (r : PipeRequest l s e) (write : r.writing = true)
    (arity : r.buffers.length ≤ 2) (pos : (r.buffers.map (·.length)).sum ≠ 0) :
    r.bytes.length = (r.buffers.map (·.length)).sum ∧
    ∃ segments, ∀ (tail : List Answer) fault cpu,
      let ctx : Context := ⟨s.external,tail,[],some [],cpu⟩
      (readBuffers r.buffers (r.buffers.map (·.length)).sum fault).run ctx =
        gatherPacket r.bytes segments fault ctx := by
  have access := r.access
  simp only [write,ite_true] at access
  have mapped := readable_site r.buffers access
  have bytes : r.bytes = r.buffers.flatMap (segmentBytes s.external r.space) := by
    unfold PipeRequest.bytes
    generalize eq : r.buffers = bs at mapped ⊢
    clear eq
    induction bs with
    | nil => rfl
    | cons a bs ih =>
      simp only [List.flatMap_cons]
      rw [segment_eq (mapped a (by simp))]
      congr 1
      exact ih (fun b mem => mapped b (by simp [mem]))
  have len : r.bytes.length = (r.buffers.map (·.length)).sum := by
    rw [bytes,List.length_flatMap]
    simp [segmentBytes]
  refine ⟨len,?_⟩
  match eq : r.buffers with
  | [] => simp [eq] at pos
  | [a] =>
    have ma := mapped a (by simp [eq])
    have nz : a.length ≠ 0 := by simpa [eq] using pos
    refine ⟨1,fun tail fault cpu => ?_⟩
    simpa [eq,bytes] using (gather_one_exact s.external r.space a r.selected ma nz (some []) cpu tail fault)
  | [a,b] =>
    have ma := mapped a (by simp [eq])
    have mb := mapped b (by simp [eq])
    refine ⟨(if a.length = 0 then 0 else 1) + (if b.length = 0 then 0 else 1),fun tail fault cpu => ?_⟩
    simpa [eq,bytes] using (gather_pair_exact s.external r.space a b r.selected ma mb (some []) cpu tail fault)
  | a::b::c::rest => simp [eq] at arity

end ProvableZdr.Llama2c.Pipe
