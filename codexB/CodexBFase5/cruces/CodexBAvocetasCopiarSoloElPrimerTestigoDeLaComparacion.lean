import CodexBAvocetasSoloCuentanLosTritosDelRetraso

/- Codex B · R1849 · Avocetas. En una fecha propia fija y con plazos dados, los tritos que puede gastar un primer testigo bastan para copiar también la ausencia. -/
namespace CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion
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

theorem paga (l : b≤u+w) (t : 3^w∣q) : ∃c,3^u*q=3^b*c := by
  have a : 3^b∣3^(u+w) := pow_dvd_pow _ l
  rw [pow_add] at a
  exact a.trans (Nat.mul_dvd_mul_left _ t)

theorem arriba (a : Opcion n d k x) (l : peso k x≤peso d n+w) (t : 3^w∣q) :
    Mejor (n+2^d*q) d k := by
  obtain ⟨c,h⟩ := paga l t
  obtain ⟨e,p⟩ := a
  refine ⟨x+2^k*c,by rw [(alzar ..).1,(alzar ..).1,e,h],?_⟩
  rw [(alzar ..).2,(alzar ..).2]
  rcases p with r|⟨r,u⟩
  · exact .inl r
  exact .inr ⟨r,by rw [empate h r];omega⟩

theorem abajo (a : Opcion (n+2^d*q) d k x) (l : peso k x≤peso d (n+2^d*q)+w)
    (t : 3^w∣q) : Mejor n d k := by
  rw [(alzar ..).2] at l
  obtain ⟨c,h⟩ := paga l t
  obtain ⟨e,p⟩ := a
  rw [(alzar ..).1,h] at e
  obtain ⟨z,f,r,b⟩ := deshace e
  refine ⟨z,f,?_⟩
  rw [(alzar ..).2] at p
  rw [←b]
  rcases p with v|⟨v,u⟩
  · exact .inl v
  rw [r,empate h v] at u
  exact .inr ⟨v,by omega⟩

theorem traslada (l : K≤d+g) (t : 3^tritos g∣q) :
    Busca (n+2^d*q) d K ↔ Busca n d K := by
  constructor
  · intro h
    obtain ⟨k,v,x,m⟩ := existe_inicial h
    exact ⟨k,v,abajo m.1 (exceso m (v.trans l)) t⟩
  intro h
  obtain ⟨k,v,x,m⟩ := existe_inicial h
  exact ⟨k,v,arriba m.1 (exceso m (v.trans l)) t⟩

end CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion
#print axioms CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion.paga
#print axioms CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion.arriba
#print axioms CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion.abajo
#print axioms CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion.traslada
