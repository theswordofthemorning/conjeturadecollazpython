import CodexBDosRelevos

/- Codex B · Se examinan preimágenes de TODA la clase excepcional.
   En cada hoja x+b*n se proyecta la progresión completa sobre 15
   tritos. Las once tablas auxiliares sólo separan dos conjuntos.
   Tanto las inclusiones como las exclusiones se revisan en el núcleo. -/
namespace CodexBFiltroDeLaExcepcion
open Salidas (iterar)
open Reinicios (peso)
open Lean Elab Tactic
set_option maxRecDepth 50000
set_option maxHeartbeats 400000000
set_option Elab.async false

def H : ℕ := 14348907
def serie (x b : ℕ) : List ℕ :=
  let g := b.gcd H
  (List.range (H/g)).map (fun i=>(x+g*i)%H)

def especial (d x b : ℕ) : Bool :=
  (d==12 && x==70696263510836 && b==228509902503936) ||
  (d==1 && x==144785947670323370 && b==467988280328060928)

def marca (m d x b : ℕ) :=
  if especial d x b then 0 else (serie x b).foldl (fun a r=>a ||| (1 <<< (r%m))) 0

def crea (m : ℕ) : ℕ → ℕ → ℕ → ℕ
| 0,x,b => if x%3=0 then 0 else marca m 0 x b
| d+1,x,b => if x%3=0 then 0 else
  marca m (d+1) x b ||| crea m d (2*x) (2*b) |||
    (if x%3=2 then crea m d ((2*x-1)/3) (2*b/3) else 0)

def fabrica : List (ℕ × ℕ) := (List.range 11).map fun i=>
  let m := 32768-i
  (m,crea m 28 87377889166 282429536481)

def tablas : List (ℕ × ℕ) := by run_tac closeMainGoal `tablas (toExpr fabrica)
def marcaR (r : ℕ) := tablas.all (fun ma=>ma.2.testBit (r%ma.1))
def valido (d x b : ℕ) := especial d x b || (serie x b).all marcaR

def examina : ℕ → ℕ → ℕ → Bool
| 0,x,b => b%3==0 && (x%3==0 || valido 0 x b)
| d+1,x,b => b%3==0 && (x%3==0 ||
    (valido (d+1) x b && examina d (2*x) (2*b) &&
    (x%3 != 2 || examina d ((2*x-1)/3) (2*b/3))))

def excluye (r : ℕ) :=
  (serie (iterar 16 r) (3^(2+peso 16 r))).all (fun a=> !marcaR a)

theorem inverso : examina 28 87377889166 282429536481=true := by decide +kernel
theorem directo : QuinceMenos.pendientes.all excluye=true := by decide +kernel

end CodexBFiltroDeLaExcepcion
#print axioms CodexBFiltroDeLaExcepcion.inverso
#print axioms CodexBFiltroDeLaExcepcion.directo
