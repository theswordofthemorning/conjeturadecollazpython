import CodexBElMapaLeeElCaminoInverso

/- Codex B · R559. Dos itinerarios coinciden hasta una altura exactamente por congruencia ternaria. -/
namespace CodexBMismosTritosMismaCelda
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem equivalencia (p : 0<v) (q : 0<u) :
    vert v≡vert u [MOD 3^(k+1)] ↔ v≡u [MOD 3^k] := by
  have a : vert v+1=3*v := by unfold vert;omega
  have b : vert u+1=3*u := by unfold vert;omega
  rw [pow_succ']
  constructor
  · intro e
    have g := e.add_right 1
    rw [a,b] at g
    exact Nat.ModEq.mul_left_cancel' (by decide : 3≠0) g
  · intro e
    have g := e.mul_left' 3
    rw [←a,←b] at g
    exact Nat.ModEq.add_right_cancel' 1 g

theorem sitio_eje (k n : ℕ) : eje k n∈piso (k+1) :=
  (CodexBUnTritoPorPisoYUnBitFinal.forma k n (by decide : 0<2)).1

theorem isometria (k : ℕ) (p : 0<v) (q : 0<u) :
    ruta k v=ruta k u ↔ v≡u [MOD 3^k] := by
  rw [←equivalencia p q]
  constructor
  · intro t
    have h := coordenada k p
    rw [t] at h
    exact h.trans (coordenada k q).symm
  · intro t
    have g := (coordenada k p).symm.trans (t.trans (coordenada k q))
    have e := unico (sitio_eje k _) (sitio_eje k _) g
    exact (unica (corto k v) (corto k u) (by decide : 0<2) (by decide : 0<2) e).1

theorem recorte (h : k≤m) (v : ℕ) : ruta m v%3^k=ruta k v := by
  induction k generalizing m v with
  | zero => rw [ruta,pow_zero,Nat.mod_one]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have e := ih (show k≤m by omega) (retorna v)
      have t : ruta (m+1) v≡ruta (k+1) v [MOD 3^(k+1)] := by
        have s : ruta m (retorna v)≡ruta k (retorna v) [MOD 3^k] := by
          unfold Nat.ModEq
          rw [e,Nat.mod_eq_of_lt (corto k _)]
        rw [ruta,ruta,pow_succ']
        exact (s.mul_left' 3).add_left _
      exact Eq.trans t (Nat.mod_eq_of_lt (corto (k+1) v))

end CodexBMismosTritosMismaCelda
#print axioms CodexBMismosTritosMismaCelda.equivalencia
#print axioms CodexBMismosTritosMismaCelda.sitio_eje
#print axioms CodexBMismosTritosMismaCelda.isometria
#print axioms CodexBMismosTritosMismaCelda.recorte
