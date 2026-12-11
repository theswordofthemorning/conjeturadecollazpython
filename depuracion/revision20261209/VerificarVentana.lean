import Init

/- Reproducción independiente del certificado finito de Leen. Se leen los
   datos crudos de V.npy (<i4) y policy_packed.npy (u1), sin sus cabeceras
   NumPy. Los márgenes de deriva se calculan con enteros matemáticos. -/
namespace VerificarVentana

@[inline] def valor (v : ByteArray) (s : Nat) : Int := Id.run do
  let i := 4*s
  let u := v[i]!.toNat + 256*v[i+1]!.toNat +
           65536*v[i+2]!.toNat + 16777216*v[i+3]!.toNat
  return if u < 2147483648 then (u : Int) else (u : Int) - 4294967296

@[inline] def impar (politica : ByteArray) (s : Nat) : Bool :=
  (politica[s/8]!.toNat).testBit (7-s%8)

def verificar (w p : Nat) (v politica : ByteArray) : Except String (Nat × Nat × Int) := do
  if w < 2 || p > 1000000 then throw "Parámetros fuera de rango."
  let estados := 3^w
  let tercio := estados/3
  if v.size != 4*estados || politica.size != (estados+7)/8 then
    throw "Las dimensiones no corresponden a la ventana."
  let mut unidades := 0
  let mut impares := 0
  let mut menor : Option Int := none
  for s in [:estados] do
    let accion := impar politica s
    if s%3 == 0 then
      if accion then throw "Acción impar en un múltiplo de tres."
      continue
    unidades := unidades+1
    let suma ← if accion then do
      if s%9 != 2 && s%9 != 8 then throw "Acción impar ilegal."
      let b := ((2*s-1)/3)%tercio
      if b%3 == 0 then throw "Hijo impar no unitario."
      pure (valor v b + valor v (b+tercio) + valor v (b+2*tercio))
    else do
      let hijo := (2*s)%estados
      if hijo%3 == 0 then throw "Hijo par no unitario."
      pure (3*valor v hijo)
    if accion then impares := impares+1
    let margen : Int := (if accion then 3000000000000 else 0) - 3000000*(p:Int)
                          + 1000000*(suma-3*valor v s)
    menor := some (match menor with | some m => min m margen | none => margen)
  return (unidades, impares, menor.getD 0)

end VerificarVentana

def main (args : List String) : IO UInt32 := do
  let [ventana, umbral, archivoV, archivoPolitica] := args
    | throw (IO.userError "Uso: ventana W numerador_tabla_sobre_un_millón V.i32 politica.u8")
  let some w := ventana.toNat? | throw (IO.userError "W debe ser natural.")
  let some p := umbral.toNat? | throw (IO.userError "El numerador debe ser natural.")
  let v ← IO.FS.readBinFile archivoV
  let politica ← IO.FS.readBinFile archivoPolitica
  match VerificarVentana.verificar w p v politica with
  | .error msg => throw (IO.userError msg)
  | .ok (unidades, impares, menor) =>
    IO.println s!"W={w} theta={p}/1000000 unidades={unidades} acciones_impares={impares} margen_minimo={menor}"
    return if menor ≥ 0 then 0 else 1
