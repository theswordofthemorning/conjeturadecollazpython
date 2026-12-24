import CodexBAvocetasCopiarLasMascaras

/- Codex B · R1163 · Avocetas. En dieciséis rondas se duplican las posiciones cubiertas para todo paso unitario módulo ochenta y uno. Cálculo de las cincuenta y cuatro posibilidades en el núcleo. -/
namespace CodexBAvocetasDieciseisRondasParaLosRestos
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}
open CodexBAvocetasCopiarLasMascaras (banda par alcance primero lee)

def aplica (b : ℕ) (p : ℕ × ℕ) :=
  let h := p.1
  let z := b &&& p.2 &&& (b >>> h)
  b ||| ((z &&& (b >>> (3*h))) <<< (2*h)) ||| ((z &&& (b >>> (2*h))) <<< (3*h))

def vuelta (g b : ℕ) :=
  (lista.map (par g)).foldl (fun u p=>u ||| aplica b p) b

def repite (g : ℕ) : ℕ → ℕ
  | 0 => banda (128*g)
  | n+1 => vuelta g (repite g n)

def correcto (e : ℕ) :=
  let g := 81+e
  let fin := banda (256*g)
  repite g 16 &&& fin = fin

instance (e : ℕ) : Decidable (correcto e) := by unfold correcto;infer_instance

set_option maxHeartbeats 2000000 in
theorem todas : ∀e<81, e%3≠0 → correcto e := by decide +kernel

theorem final (w : e<81) (h : e%3≠0) (l : i<256*(81+e)) :
    (repite (81+e) 16).testBit i=true := by
  have b := congrArg (fun n : ℕ=>n.testBit i) (todas e w h)
  have a := (alcance ..).mpr l
  simp only [Nat.testBit_and,a,Bool.and_true] at b
  exact b

end CodexBAvocetasDieciseisRondasParaLosRestos
#print axioms CodexBAvocetasDieciseisRondasParaLosRestos.todas
#print axioms CodexBAvocetasDieciseisRondasParaLosRestos.final
