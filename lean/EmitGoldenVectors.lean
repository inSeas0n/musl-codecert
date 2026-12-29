import MuslCodeCert.Spec.VectorSchema

open MuslCodeCert.Spec.VectorSchema

def main (args : List String) : IO Unit := do
  let payload := renderMuslGoldenDocument
  match args with
  | ["--stdout"] =>
    IO.print payload
  | ["--out", outPath] =>
    IO.FS.writeFile outPath payload
  | [] =>
    IO.print payload
  | _ =>
    throw (IO.userError "Usage: emit_golden_vectors [--stdout | --out <path>]")
