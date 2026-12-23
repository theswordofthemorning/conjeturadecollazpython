import CodexBRutasDeRelevo

/- Codex B · Propone los árboles en la propia elaboración. La búsqueda
   usa páginas de 16384 bits. La comprobación leerá directamente cada
   fila completa, sin presuponer la corrección de esta búsqueda. -/
namespace CodexBBuscaDeRelevos
open Lean Elab Tactic
open CodexBFranjasTernarias (uno liston)
open CodexBRondasDeRelevo (fila)
open CodexBSemillaLigera (M)
open CodexBMapaDeBits (pinta arma)
open CodexBRutasDeRelevo (Ruta modulo valida)
set_option maxRecDepth 40000
set_option maxHeartbeats 400000000
set_option Elab.async false

def trozos : ℕ → ℕ → List ℕ
| 0,x => [x]
| d+1,x =>
  let t := 16384 <<< d
  trozos d (x &&& uno t) ++ trozos d (x >>> t)

def marcados : ℕ → ℕ → ℕ → List ℕ
| 0,x,r => if x=0 then [] else [r]
| k+1,x,r =>
  if x=0 then [] else
  let s := 1 <<< k
  marcados k (x &&& uno s) r ++ marcados k (x >>> s) (r+s)

def huecos := marcados 26 ((uno M) ^^^ ((fila 28 ||| liston 1 3 24) &&& uno M)) 0
abbrev Paginas := Array (Array ℕ)
def mira (t : Paginas) (d r : ℕ) :=
  let j := r%M
  ((t[d]!)[j/16384]!).testBit (j%16384)

def ruta (t : Paginas) : ℕ → ℕ → ℕ → ℕ
| 0,_,r => if mira t 0 r then 1 else 0
| d+1,h,r =>
  if mira t (d+1) r then 1 else
  if h=0 then 0 else
  let p := ruta t d h (2*r)
  if p≠0 then 2*p else
  if r%3≠2 then 0 else
  let q := ruta t d (h-1) ((2*r-1)/3)
  if q=0 then 0 else 2*q+1

def busca (t : Paginas) : ℕ → ℕ → ℕ → Ruta
| 0,_,_ => .final 0
| k+1,h,r =>
  let p := ruta t 28 h r
  if p≠0 ∨ h=8 then .final p else
  .divide (busca t k (h+1) r) (busca t k (h+1) (r+modulo h))
    (busca t k (h+1) (r+2*modulo h))

def genera : List (ℕ × Ruta) :=
  let t := ((List.range 29).map (fun d=>(trozos 12 (fila d)).toArray)).toArray
  huecos.map (fun r=>(r,busca t 9 0 r))

def datos : List (ℕ × Ruta) := by run_tac closeMainGoal `datos (toExpr genera)
theorem tamano : datos.length=1648 := by decide +kernel

def revisa (p : ℕ × Ruta) := if valida 0 p.1 p.2 then some p.1 else none
def lote (i : ℕ) := pinta revisa 0
  (arma (0,Ruta.final 0) Prod.fst 12 0 ((datos.drop (103*i)).take 103))

def extra0 : ℕ := by run_tac closeMainGoal `extra0 (mkRawNatLit (lote 0))
theorem prueba0 : extra0=lote 0 := by decide +kernel

end CodexBBuscaDeRelevos
#print axioms CodexBBuscaDeRelevos.tamano
#print axioms CodexBBuscaDeRelevos.prueba0
