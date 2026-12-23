import CodexBValidaTarjetas

/- Codex B · Generación de candidatos. La igualdad del último mapa
   comprueba la exhaustividad. La verificación separada de cada camino
   se hace en el módulo que usa este árbol. -/
namespace CodexBArbolDeTarjetas
open Lean Elab Tactic
open CodexBFranjasTernarias (uno liston)
open CodexBRondasDeRelevo (fila fila27)
open CodexBSemillaLigera (M)
open CodexBMapaDeBits (pinta arma)
open CodexBRutasDeRelevo (Ruta modulo)
open CodexBBuscaDeRelevos (trozos marcados Paginas ruta)
open CodexBValidaTarjetas (sirve Arbol pos)
set_option maxRecDepth 80000
set_option maxHeartbeats 600000000
set_option Elab.async false

def huecos := marcados 26 ((uno M) ^^^ ((fila27 ||| liston 1 3 24) &&& uno M)) 0

def busca (t : Paginas) : ℕ → ℕ → ℕ → Ruta
| 0,_,_ => .final 0
| k+1,h,r =>
  let p := ruta t 27 h r
  if p≠0 ∨ sirve h r then .final p else
  .divide (busca t k (h+1) r) (busca t k (h+1) (r+modulo h))
    (busca t k (h+1) (r+2*modulo h))

def genera : Arbol :=
  let t := ((List.range 28).map (fun d=>(trozos 12 (fila d)).toArray)).toArray
  arma (0,Ruta.final 0) Prod.fst 20 0 (huecos.map (fun r=>(r,busca t 9 0 r)))

noncomputable def datos : Arbol := by run_tac closeMainGoal `datos (toExpr genera)
def bits : ℕ := by run_tac closeMainGoal `bits (mkRawNatLit ((uno M) ^^^ ((fila27 ||| liston 1 3 24) &&& uno M)))

theorem coincide : bits=pinta pos 0 datos := by decide +kernel
theorem todos : ((fila27 ||| bits ||| liston 1 3 24) &&& uno M)=uno M := by decide +kernel

end CodexBArbolDeTarjetas
#print axioms CodexBArbolDeTarjetas.coincide
#print axioms CodexBArbolDeTarjetas.todos
