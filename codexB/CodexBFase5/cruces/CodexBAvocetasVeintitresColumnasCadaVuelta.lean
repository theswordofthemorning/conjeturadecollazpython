import CodexBAvocetasLosTresPlazosDeVeintitresColumnas

/- Codex B · R1054 · Avocetas. Una progresión infinita de alturas con veintitrés columnas seguidas y sus tres plazos exactos. En la ventana completa a plazo mínimo el único reparto posible es el tercero. -/
namespace CodexBAvocetasVeintitresColumnasCadaVuelta
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasElMismoTramoCadaVuelta (valor)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBEncuentroDieciseis (continua)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y i j h d k p q r w : ℕ}
open CodexBAvocetasUnEncuentroAntesDeLaAltura (Evita Separadas exacto)
open CodexBAvocetasDecision (acierta lectura)
open CodexBRedDePlazo (evita sin)
open CodexBAvocetasDosFases (uno)
variable {v : Cuatro}
open CodexBAvocetasElPlazoDeLasCuatroLlegadas (cuatro Libres comprueba certificado reparto)
open CodexBAvocetasCertificado (prueba exacta)
open Reinicios (peso)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CodexBAvocetasLosTresPlazosDeVeintitresColumnas (plazo base tres mejor)
open CodexBAvocetasLaPosicionDeLaCopia (desplaza)
open CodexBAvocetasElMismoTramoCadaVuelta (racha)
open CodexBAvocetasDecision (tablero)

def altura (r : ℕ) := 20+r*4374
def inicio (r : ℕ) := desplaza 20 8 3845 (r*4374) 614402
def ramas (r j : ℕ) := numero 0 1 (altura r) (inicio r+j)

theorem datos (r : ℕ) (t : j≤22) :
    Firma (altura r) (inicio r+j) 8 3845 :=
  racha (w:=7) base r j t

theorem dentro (r : ℕ) :
    0 < inicio r ∧ inicio r+22<2^(altura r) := by
  refine ⟨?_,(datos r le_rfl).bajo⟩
  unfold inicio desplaza
  omega

theorem todos (r q : ℕ) (t : j≤22) (a : k<3) :
    Juntas k q (ramas r j) ↔ altura r+plazo k≤q :=
  tres (datos r t) a

theorem minimo (r q : ℕ) (t : j≤22) :
    acierta q (ramas r j)=true ↔ altura r+76≤q :=
  mejor (datos r t)

theorem forzoso (r : ℕ) (t : j≤22) (a : k<3) :
    Juntas k (altura r+76) (ramas r j) ↔ k=2 := by
  rw [todos r _ t a]
  unfold plazo
  split <;> omega

theorem exige {L : ℕ} (b : L≤22) (a : tablero 0 1 L (altura r) q=true) :
    altura r+76≤q := by
  obtain ⟨l,h⟩ := dentro r
  obtain ⟨j,t,k,u,g⟩ := (CodexBAvocetasDecision.exacto ..).mp a (inicio r) l (by omega)
  exact (minimo r q (t.trans b)).mp ((lectura ..).mpr ⟨k,u,g⟩)

end CodexBAvocetasVeintitresColumnasCadaVuelta
#print axioms CodexBAvocetasVeintitresColumnasCadaVuelta.datos
#print axioms CodexBAvocetasVeintitresColumnasCadaVuelta.dentro
#print axioms CodexBAvocetasVeintitresColumnasCadaVuelta.todos
#print axioms CodexBAvocetasVeintitresColumnasCadaVuelta.minimo
#print axioms CodexBAvocetasVeintitresColumnasCadaVuelta.forzoso
#print axioms CodexBAvocetasVeintitresColumnasCadaVuelta.exige
