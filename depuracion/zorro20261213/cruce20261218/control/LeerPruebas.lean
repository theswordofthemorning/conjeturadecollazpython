import Cruce
import MasCotas
import Blancos
import Lean.Util.FoldConsts

/- Análisis local de los tipos y las pruebas en el entorno de Lean.
   No se modifican las fuentes. Se descartan Mathlib y la biblioteca básica. -/
open Lean

def fuente (e : Environment) (c : Name) : Name := Id.run do
  let some i := e.getModuleIdxFor? c | return .anonymous
  return e.header.modules[i]!.module

def guardarModulo (m : Name) : Bool :=
  m.getRoot == `Level || m.getRoot == `CollatzPosDens ||
  [`Cruce,`Censo,`Raices,`Cotas,`Visitas,`Tarifa,`Tramos,`Prefijos,`Cota,`BasesPadres,
   `MasCotas,`Blancos,`Masas,`Primeros,`QuinceMenos,`Reinicios,`TresCimas,`Contraofensiva,`Salidas,`PuenteFases].contains m

run_cmd do
  let e ← getEnv
  IO.FS.withFile "pruebas.tsv" .write fun h => do
    for (c,i) in e.constants.toList do
      let m := fuente e c
      if guardarModulo m then
        let vs := i.getUsedConstantsAsSet.toList.filter fun v => guardarModulo (fuente e v)
        let texto := String.intercalate "\t" (vs.map (·.toString))
        let cuerpo := if i.isTheorem then
          if i.value? (allowOpaque := true) |>.isSome then "teorema" else "opaco"
          else match i with
            | .axiomInfo _ => "axioma"
            | _ => "otro"
        h.putStrLn s!"{m}\t{c}\t{cuerpo}\t{texto}"
