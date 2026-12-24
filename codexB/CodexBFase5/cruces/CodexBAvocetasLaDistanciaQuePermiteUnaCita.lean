import CodexBAvocetasLasDosCifrasDelReloj

/- Codex B · R1111 · Avocetas. Reunirse obliga a que la distancia reflejada en el corte sea menor que tres a la t. Basta una sola pareja de índices distintos. -/
namespace CodexBAvocetasLaDistanciaQuePermiteUnaCita
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}
open CodexBAvocetasElPrecioDeUnRelojAnterior (separa grande gasto)
open CodexBAvocetasElPocoCrecimientoDeUnaVisita (coste umbral tiempo lento grande_umbral)
open CodexBAvocetasNingunRelojAntesDelCorte (Alta alta espacio previo)
open CodexBAvocetasTrasladarLasDosReuniones (cambia lee)
open CodexBAvocetasTodoElRelojEnLaLlegada (tableroK cita acierto margen)
open CodexBAvocetasLasDosCifrasDelReloj (factor resto cabe completa salida cotas cruza)
open CodexBAvocetasUnRepresentantePorResiduo (igual)

theorem separa (A : a≤t) (B : b≤t) (g : 3^t*(k+1)≤m) (p q : ℕ) :
    iterar a (lista m k p)=iterar b (lista m k q) ↔
    factor t a m k p*(p+1)=factor t b m k q*(q+1) ∧
      resto t a m k p+factor t b m k q*k=resto t b m k q+factor t a m k p*k := by
  rw [←igual (cruza A B g p q) (cruza B A g q p),
    ←add_assoc,←add_assoc,←salida A (cabe g),←salida B (cabe g)]
  constructor
  · intro e;rw [e];ring
  intro e
  rw [add_right_comm] at e
  have l := Nat.add_right_cancel (Nat.add_right_cancel e)
  exact Nat.eq_of_mul_eq_mul_left (by positivity) l

theorem menor (h : x<y) (g : U+y*k=V+x*k) (b : V<M) : k<M := by
  have e : (x+1)*k≤y*k := Nat.mul_le_mul_right _ h
  rw [add_mul,one_mul] at e
  omega

theorem corta (A : a≤t) (B : b≤t) (g : 3^t*(k+1)≤m) (l : p≠q)
    (e : iterar a (lista m k p)=iterar b (lista m k q)) : k<3^t := by
  obtain ⟨u,v⟩ := (separa A B g p q).mp e
  rcases lt_trichotomy (factor t a m k p) (factor t b m k q) with h|h|h
  · exact menor h v (cotas B ..).2.2
  · rw [←h] at u
    exact (l (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (cotas A ..).1 u))).elim
  exact menor h v.symm (cotas A ..).2.2

theorem necesaria (g : 3^t*(k+1)≤m) (h : acierta t (lista m k)=true) : k<3^t := by
  obtain ⟨j,_,⟨a,A,b,B,e⟩,_⟩ := (lectura ..).mp h
  exact corta A B g (by omega : 0≠j+1) e

end CodexBAvocetasLaDistanciaQuePermiteUnaCita
#print axioms CodexBAvocetasLaDistanciaQuePermiteUnaCita.separa
#print axioms CodexBAvocetasLaDistanciaQuePermiteUnaCita.menor
#print axioms CodexBAvocetasLaDistanciaQuePermiteUnaCita.corta
#print axioms CodexBAvocetasLaDistanciaQuePermiteUnaCita.necesaria
