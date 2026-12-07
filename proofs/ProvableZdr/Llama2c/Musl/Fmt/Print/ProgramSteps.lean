import ProvableZdr.Llama2c.Musl.Fmt.Print.Replay

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio Stdio.Formats

theorem SuccessfulBytes.refl (s : FileSink) (f : BitVec 64) (m : KernelData) : SuccessfulBytes s f [] m m :=
  fun clean => ⟨clean,s.nil f m⟩

theorem LocalEnd.mono {s f finish xs t c d} (h : LocalEnd s f finish xs t c) (le : c≤d) :
    LocalEnd s f finish xs t d := by
  obtain ⟨o,path,done_,effect,all_,nt⟩ := h.execution
  exact ⟨h.start,o,path.mono le,done_,effect,all_,nt⟩

theorem ReachesChild.mono {t d action frame a b} (h : ReachesChild t d action frame a) (le : a≤b) :
    ReachesChild t d action frame b := by
  refine ⟨h.start,fun stack => ?_⟩
  obtain ⟨u,ent,steps⟩ := h.path stack
  exact ⟨u,ent,steps.mono le⟩

theorem WriteProgram.mono {s w l l' c c' f finish xs t} (h : WriteProgram s w l c f finish xs t)
    (lim : l≤l') (cost : c≤c') : WriteProgram s w l' c' f finish xs t := by
  induction xs generalizing t with
  | nil => exact LocalEnd.mono h cost
  | cons x xs ih =>
    rcases h with end_|⟨kind,d,ctx,frame,visit,rest⟩
    · exact .inl (end_.mono cost)
    refine .inr ⟨kind,d,ctx,frame,⟨visit.reached.mono cost,visit.args,visit.quiet,visit.admitted,Nat.le_trans visit.size lim⟩,?_⟩
    intro o rs post
    obtain ⟨eff,u,store,back,cont⟩ := rest o rs post
    exact ⟨eff,u,store,back,ih cont⟩

theorem LocalEnd.prefix {s f finish xs t u a b} (h : LocalEnd s f finish xs u b)
    (start : LocalStart t) (path : StepsLe image a t u) (quiet : SuccessfulBytes s f [] t.cursor.store u.cursor.store) :
    LocalEnd s f finish xs t (a+b) := by
  have route := path
  obtain ⟨_,_,steps⟩ := route
  have same := stepsN_store steps
  obtain ⟨o,run,good,eff,all_,nt⟩ := h.execution
  refine ⟨start,o,path.exec run,good,by simpa using quiet.append eff,all_,?_⟩
  intro unarmed
  have later := nt unarmed
  unfold NoArmedTimer at later
  rwa [same] at later

theorem WriteProgram.prefix {s w l f finish xs t u a b} (h : WriteProgram s w l b f finish xs u)
    (start : LocalStart t) (path : StepsLe image a t u) (quiet : SuccessfulBytes s f [] t.cursor.store u.cursor.store) :
    WriteProgram s w l (a+b) f finish xs t := by
  cases xs with
  | nil => exact LocalEnd.prefix h start path quiet
  | cons x xs =>
    rcases h with end_|⟨kind,d,ctx,frame,visit,rest⟩
    · exact .inl (end_.prefix start path quiet)
    refine .inr ⟨kind,d,ctx,frame,⟨visit.reached.prefix start path,visit.args,?_,visit.admitted,visit.size⟩,?_⟩
    · exact (by simpa using quiet.append visit.quiet)
    · intro o rs post
      obtain ⟨eff,v,store,back,cont⟩ := rest o rs post
      exact ⟨eff,v,store,back,cont.mono (Nat.le_refl _) (by omega)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
