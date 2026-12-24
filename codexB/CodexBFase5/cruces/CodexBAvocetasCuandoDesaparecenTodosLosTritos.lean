import CodexBAvocetasElAcuerdoEnUnDestinoPrescrito

/- Codex B · R1852 · Avocetas. Si el rival no dispone de más horas, basta un período binario bajo el acuerdo local. Se incluyen el reloj igual y el adelanto estricto. -/
namespace CodexBAvocetasCuandoDesaparecenTodosLosTritos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace empate)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas misma)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro real)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial opcion existe_inicial cola razon)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos acota mon sube_peso exceso)
open CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion (paga arriba abajo traslada)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso trozo fecha ventana misma_ventana igual_esquina)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco orden siempre)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza primera alcanza previa fijo)

theorem sube_previa (p : Previa d n) (a : d≤D) (q : ℕ) : Previa d (n+2^D*q) := by
  intro i u
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (u.le.trans a)
  rw [e,pow_add,mul_assoc,(alzar ..).2]
  exact p i u

theorem copia_real (s : Seguro n H) (a : d≤D) (u : d≤H) (v : K≤H)
    (l : K≤d+g) (b : Previa d n ∨ d≤K+1) (q : ℕ) :
    Realiza (n+paso D g*q) d K ↔ Realiza n d K := by
  have p : Previa d (n+paso D g*q) ∨ d≤K+1 := by
    rcases b with p|t
    · rw [paso,mul_assoc];exact Or.inl (sube_previa p a _)
    exact Or.inr t
  rw [fijo (s _ (Nat.le_add_right ..)) u v p,fijo (s n le_rfl) u v b,fecha a l q]

theorem binaria (s : Seguro n H) (a : d≤D) (u : d≤H) (v : K≤d)
    (b : Previa d n ∨ d≤K+1) (q : ℕ) :
    Realiza (n+2^D*q) d K ↔ Realiza n d K := by
  have e : paso D 0=2^D := by rw [paso,show tritos 0=0 by decide,pow_zero,mul_one]
  rw [←e]
  exact copia_real s a u (v.trans u) v b q

theorem estricta (s : Seguro n H) (a : d≤D) (u : d≤H) (q : ℕ) :
    (∃k<d,Cita (n+2^D*q) d k) ↔ ∃k<d,Cita n d k := by
  rcases Nat.eq_zero_or_pos d with rfl|p
  · simp
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  simp only [Nat.lt_succ_iff]
  exact binaria s a u (Nat.le_succ _) (Or.inr le_rfl) q

end CodexBAvocetasCuandoDesaparecenTodosLosTritos
#print axioms CodexBAvocetasCuandoDesaparecenTodosLosTritos.sube_previa
#print axioms CodexBAvocetasCuandoDesaparecenTodosLosTritos.copia_real
#print axioms CodexBAvocetasCuandoDesaparecenTodosLosTritos.binaria
#print axioms CodexBAvocetasCuandoDesaparecenTodosLosTritos.estricta
