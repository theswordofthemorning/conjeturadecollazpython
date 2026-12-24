import CodexBAvocetasElPeriodoReducidoDeLosDosRelojes

/- Codex B · R1851 · Avocetas. La comparación decide la llegada a un destino de fecha propia fija si el prefijo es firme o el rival dispone de al menos esa fecha menos uno. -/
namespace CodexBAvocetasElAcuerdoEnUnDestinoPrescrito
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

def Realiza (n d K : ℕ) := ∃k≤K,Cita n d k

theorem primera (s : ¬Vuelco H n) (a : d≤H) (l : k≤H)
    (m : Primero n (iterar d n) k x) : Opcion n d k x := by
  have p : Previa k x :=
    siempre s l m.1.le fun j b u=>alta m u b.le
  have v := orden s l a p m.1.le le_rfl m.2.1.symm
  exact ⟨m.2.1,v.lt_or_eq.imp_right fun r=>⟨r,m.1⟩⟩

theorem alcanza (s : ¬Vuelco H n) (a : d≤H) (l : k≤H)
    (p : Previa d n) (t : Opcion n d k x) : x<n := by
  by_contra! h
  rcases t.2 with u|⟨_,u⟩
  · exact u.not_ge (orden s a l p le_rfl h t.1)
  exact u.not_ge h

theorem previa (s : ¬Vuelco H n) (a : d≤H) (b : d≤K+1)
    (h : ¬Realiza n d K) : Previa d n := by
  apply siempre s a le_rfl
  intro i u v
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le u.le
  by_contra! t
  exact h ⟨r,by omega,_,t,by rw [←sumar,←e]⟩

theorem fijo (s : ¬Vuelco H n) (a : d≤H) (l : K≤H)
    (b : Previa d n ∨ d≤K+1) : Realiza n d K ↔ Busca n d K := by
  constructor
  · intro h
    obtain ⟨k,u,x,m⟩ := minimo (n:=n) (y:=iterar d n) (K:=K) h
    exact ⟨k,u,x,primera s a (u.trans l) m⟩
  rintro ⟨k,u,x,v⟩
  by_contra h
  have p := b.elim id (fun r=>previa s a r h)
  have r := alcanza s a (u.trans l) p (show Opcion n d k x from v)
  exact h ⟨k,u,x,r,v.1⟩

end CodexBAvocetasElAcuerdoEnUnDestinoPrescrito
#print axioms CodexBAvocetasElAcuerdoEnUnDestinoPrescrito.primera
#print axioms CodexBAvocetasElAcuerdoEnUnDestinoPrescrito.alcanza
#print axioms CodexBAvocetasElAcuerdoEnUnDestinoPrescrito.previa
#print axioms CodexBAvocetasElAcuerdoEnUnDestinoPrescrito.fijo
