import CodexBUnViajeroParaCadaDireccion

/- Codex B · R562. Proyectar la dirección consiste en olvidar sólo los tritos altos del itinerario. -/
namespace CodexBBorrarTritosAltosDelPlano
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBTodoViajeroTocaLaUltimaTerceraParte (cabecera punto frente pertenece en_frente)
open CodexBElDestinoAltoRecuerdaAlBajo (nivel escala bajo escribe limite)
open CodexBLosPisosDelFrenteTernario (piso tabla forma altura)
open CodexBElFrenteAgotaLosPisos (sitio)
open CodexBDosMandosParaElFrente (boton gira sube_piso)
open CodexBReglasDeLaVueltaYElAscenso (mismo arriba divide unico impar)
open CodexBUnaSolaVueltaPorPiso (en_piso vueltas)
open CodexBCadaCandidataTieneOrigenUnico (centro normal pertenece_centro mismo_centro)
open CodexBDosOCuatroPosicionesPorEntrada (ancho hijo posicion)
open CodexBElPrecioDeLaDireccionEnElFrente (precio fecha cotas completa)
open CodexBUnTritoPorPisoYUnBitFinal (posicionT salto tipo tipo_bit legal paridad hijos)
open CodexBLaTablaCompletaDeDirecciones (unica)
open CodexBElCosteDeUnTritoEsUnoDosOCuatro (coste letra total)
open CodexBTrazo (Trazo junta)
open CodexBUnTritoEsUnCaminoReal (vert raiz retorna vivo abre ecuacion recorre)
open CodexBElItinerarioDeLosTritos (ruta trozos corto positivo camino salida)
open CodexBLaRecursionModularDeLaDireccion (eje bit regla)
open CodexBElMapaLeeElCaminoInverso (cancela coordenada cola semilla prepara direccion lee)
open CodexBMismosTritosMismaCelda (isometria recorte sitio_eje)
open CodexBElRecorridoConservaElCociente (division franja sufijo todas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem baja (p : y∈piso (m+1)) (k : ℕ) :
    posicionT k (ruta k (semilla y)) (cola y)=centro (k+1) y := by
  obtain ⟨a,l,e⟩ := prepara p
  apply unico (CodexBUnTritoPorPisoYUnBitFinal.forma k _ a).1
    (pertenece_centro (forma p).2.2 _)
  apply cancela (b:=cola y)
  apply (bit k _ _).trans
  apply (coordenada k l).symm.trans
  rw [e]
  exact (normal _ _).symm.mul_left _

theorem proyecta (h : k≤m) (u : n<3^m) (v : b<2) :
    centro (k+1) (posicionT m n b)=posicionT k (n%3^k) b := by
  obtain ⟨f,g⟩ := lee u v
  have t := recorte h (semilla (posicionT m n b))
  rw [f] at t
  rw [←baja (CodexBUnTritoPorPisoYUnBitFinal.forma m n v).1 k,←t,g]

theorem igualdad (h : k≤m) (u : i<3^m) (t : j<3^m) (v : b<2) (r : c<2) :
    posicionT m i b≡posicionT m j c [MOD 3^(k+1)] ↔ i≡j [MOD 3^k] ∧ b=c := by
  have s := proyecta h u v
  have a := proyecta h t r
  constructor
  · intro e
    have f : posicionT k (i%3^k) b=posicionT k (j%3^k) c := by
      rw [←s,←a]
      exact congrArg (fun x=>2*3^(k+1)+x) e
    exact unica (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) v r f
  · rintro ⟨e,rfl⟩
    rw [show i%3^k=j%3^k from e] at s
    exact ((normal (k+1) _).symm.trans (by rw [s,←a];exact normal _ _))

theorem sube (g : n<3^k) (l : j<3) (v : b<2) :
    n+j*3^k<3^(k+1) ∧
    centro (k+1) (posicionT (k+1) (n+j*3^k) b)=posicionT k n b := by
  have t : n+j*3^k<3^(k+1) := by
    interval_cases j <;> rw [pow_succ] <;> omega
  exact ⟨t,by rw [proyecta (Nat.le_succ k) t v,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt g]⟩

end CodexBBorrarTritosAltosDelPlano
#print axioms CodexBBorrarTritosAltosDelPlano.baja
#print axioms CodexBBorrarTritosAltosDelPlano.proyecta
#print axioms CodexBBorrarTritosAltosDelPlano.igualdad
#print axioms CodexBBorrarTritosAltosDelPlano.sube
