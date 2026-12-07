import ProvableZdr.Llama2c.Pipe.SinkTransfer

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude Spec.Llama2c Composition

/-- The device component of the composition. The site supplies the saved syscall and
its charge. Every accepted packet returns to user space with the exact queue transfer. -/
theorem device (l : Launch) : PipeDevice l := by
  constructor
  intro s e p frame safe quiet r
  have classify {writing bs} (shape : PipeShape s r.space e writing bs)
      (direction : r.writing = writing) (buffers : r.buffers = bs) : PipeTurn r := by
    cases shape with
    | read nr fd =>
      exact scalar_read_turn p frame safe quiet.1 r direction buffers nr fd quiet.2
    | readv nr fd arity vec =>
      exact vector_read_turn p frame safe quiet.1 r nr fd arity (buffers ▸ vec) direction quiet.2
    | write nr fd =>
      exact scalar_write_turn p frame safe quiet.1 r nr fd direction buffers (r.short direction) quiet.2
    | writev nr fd arity vec =>
      exact vector_write_turn p frame safe quiet.1 r nr fd arity (buffers ▸ vec) direction (r.short direction) quiet.2
  exact classify r.shape rfl rfl

end ProvableZdr.Llama2c.Pipe
