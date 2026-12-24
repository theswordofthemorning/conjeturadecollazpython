import CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion

/- Codex B · R1573 · Avocetas. Dentro de cualquier progresión de base positiva hay otra donde un mismo lado finito basta para decidir los dos plazos de todos los orígenes. -/
namespace CodexBAvocetasUnCuadroComunEnCualquierFamilia
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasReconocerUnaListaEntreDosExtremos (Cabe Cuadro Ensayo cierra completa lee)
open CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista (grande misma repite_aqui)
open CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion (Repite Ventana decide_fila)
open CodexBAvocetasLaPruebaFinitaDeCualquierOrigen (cualquier_origen)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasDosTestigosQueCierranElDiagrama (basta)
open CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso (uniforme)
open CodexBAvocetasUnaBajadaDentroDeCualquierProgresion (dentro)
open CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir (cero)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (completo)

theorem inicio (v : iterar D n<n) (t : Cita n 0 k) : Termina n (max D k) := by
  intro i j h
  have a : i≤D := le_of_not_gt fun u=>u.ne
    (h.2 D u.le 0 (Nat.zero_le _) (eje.mpr v)).1
  have b : j≤k := le_of_not_gt fun u=>u.ne (h.2 0 (Nat.zero_le _) k u.le t).2
  exact ⟨a.trans (le_max_left ..),b.trans (le_max_right ..)⟩

theorem acota (p : 0<A) (v : ∀q,iterar D (A*q+B)<A*q+B) :
    ∃C>0,∃b H,∀q,Termina (A*(C*q+b)+B) H := by
  by_cases u : 3∣B
  · obtain ⟨C,h,b,_,K,t⟩ := uniforme (by positivity : 0<A*3) B
    refine ⟨3*C,by positivity,3*b,max D K,fun q=>?_⟩
    obtain ⟨k,g,r⟩ := t q
    rw [mul_assoc] at r
    rw [mul_assoc 3,←mul_add]
    have z : 3∣A*(3*(C*q+b))+B :=
      dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _) u
    exact sigue (basta z (v _) r) (max_le_max le_rfl g)
  obtain ⟨C,h,b,k,t⟩ := cero p u
  exact ⟨C,h,b,max D k,fun q=>inicio (v _) (t q)⟩

theorem acotada (p : 0<A) (v : 0<B) :
    ∃C>0,∃b H,∀q,Termina (A*(C*q+b)+B) H := by
  obtain ⟨M,m,r,D,h⟩ := dentro p v
  have u (q : ℕ) : A*M*q+(A*r+B)=A*(M*q+r)+B := by ring
  obtain ⟨C,l,b,H,t⟩ := acota (D:=D) (B:=A*r+B) (by positivity : 0<A*M)
    (by intro q;rw [u];exact h q)
  refine ⟨M*C,by positivity,M*b+r,H,fun q=>?_⟩
  rw [show M*C*q+(M*b+r)=M*(C*q+b)+r by ring,←u]
  exact t q

end CodexBAvocetasUnCuadroComunEnCualquierFamilia
#print axioms CodexBAvocetasUnCuadroComunEnCualquierFamilia.inicio
#print axioms CodexBAvocetasUnCuadroComunEnCualquierFamilia.acota
#print axioms CodexBAvocetasUnCuadroComunEnCualquierFamilia.acotada
