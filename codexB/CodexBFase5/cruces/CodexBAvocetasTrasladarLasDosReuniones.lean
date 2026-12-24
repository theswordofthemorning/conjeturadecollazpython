import CodexBAvocetasNoVolverAlTramoImpar

/- Codex B · R1087 · Avocetas. El tablero al borde se decide con los relojes posteriores al corte. La regla de sustitución vale para los tres repartos. -/
namespace CodexBAvocetasTrasladarLasDosReuniones
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasElRestoAlSumarUno (resto identidad limite)
open CodexBAvocetasLosImparesDelBorde (fila mas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
open CodexBAvocetasNoVolverAlTramoImpar (cita)

theorem cambia {f g : Cuatro} (H : ∀p≤3, ∀q≤3, Cita s (f p) (f q) ↔ Cita t (g p) (g q))
    (h : k<3) : Juntas k s f ↔ Juntas k t g := by
  have a : izq k≤3 := by unfold izq;split <;> decide
  have b : der k≤3 := by unfold der;split <;> decide
  exact and_congr (H 0 (by decide) (k+1) (by omega)) (H _ a _ b)

theorem lee {f g : Cuatro} (H : ∀p≤3, ∀q≤3, Cita s (f p) (f q) ↔ Cita t (g p) (g q)) :
    acierta s f=true ↔ acierta t g=true := by
  rw [lectura,lectura]
  constructor <;> rintro ⟨k,l,g⟩
  · exact ⟨k,l,(cambia H l).mp g⟩
  exact ⟨k,l,(cambia H l).mpr g⟩

theorem columna (d : ℕ) : numero 0 1 d (2^d-1)=fila (2^d) := by
  funext p
  simp only [numero,CodexBTodasLasClasesEnCadaLinea.linea,one_mul,zero_add,fila,mul_add,mul_one]
  have : 0<2^d := by positivity
  omega

theorem borde (A : 3≤t) (D : 3*t+3≤d) :
    acierta (d+t) (numero 0 1 d (2^d-1))=true ↔ acierta t (fila (3^d))=true := by
  rw [columna]
  exact lee fun _ h _ g=>cita A D h g

end CodexBAvocetasTrasladarLasDosReuniones
#print axioms CodexBAvocetasTrasladarLasDosReuniones.cambia
#print axioms CodexBAvocetasTrasladarLasDosReuniones.lee
#print axioms CodexBAvocetasTrasladarLasDosReuniones.columna
#print axioms CodexBAvocetasTrasladarLasDosReuniones.borde
