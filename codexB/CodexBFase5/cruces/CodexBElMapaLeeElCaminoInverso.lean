import CodexBLaRecursionModularDeLaDireccion

/- Codex B · R558. Coinciden los tritos del piso y los de la órbita calculada hacia atrás. -/
namespace CodexBElMapaLeeElCaminoInverso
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem cancela (e : 2^b*x≡2^b*y [MOD 3^k]) : x≡y [MOD 3^k] :=
  Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow k b (by decide : Nat.Coprime 3 2)) e

theorem coordenada (k : ℕ) (p : 0<v) :
    vert v≡eje k (ruta k v) [MOD 3^(k+1)] := by
  induction k generalizing v with
  | zero =>
    rw [ruta,show eje 0 0=8 by decide +kernel]
    change (3*v-1)%3=8%3
    omega
  | succ k ih =>
    have r := regla k (ruta (k+1) v)
    have h : tipo (ruta (k+1) v)=tipo v := by unfold tipo;rw [(trozos k v).1]
    rw [h,(trozos k v).1,(trozos k v).2] at r
    have t := (ih (vivo p)).mul_left' 3
    rw [←pow_succ'] at t
    apply cancela (b:=2^(v%3))
    rw [ecuacion p]
    exact (t.add_right _).trans r.symm

theorem destino (yq : y∈piso (k+1)) (h : b<2) (p : 0<v) (e : vert v=2^b*y) :
    posicionT k (ruta k v) b=y := by
  apply unico (CodexBUnTritoPorPisoYUnBitFinal.forma k _ h).1 yq
  apply cancela (b:=b)
  rw [←e]
  exact (bit k (ruta k v) b).trans (coordenada k p).symm

def cola (y : ℕ) := 2-y%3
def semilla (y : ℕ) := (2^(cola y)*y+1)/3

theorem prepara (q : y∈piso w) :
    cola y<2 ∧ 0<semilla y ∧ vert (semilla y)=2^(cola y)*y := by
  obtain ⟨_,_,h⟩ := forma q
  have t : y%3=1 ∨ y%3=2 := by omega
  unfold semilla cola vert
  rcases t with t|t <;> rw [t] <;> norm_num <;> omega

theorem direccion (q : y∈piso (k+1)) :
    posicionT k (ruta k (semilla y)) (cola y)=y := by
  obtain ⟨h,p,e⟩ := prepara q
  exact destino q h p e

theorem lee (g : n<3^k) (h : b<2) :
    ruta k (semilla (posicionT k n b))=n ∧ cola (posicionT k n b)=b := by
  have q := (CodexBUnTritoPorPisoYUnBitFinal.forma k n h).1
  exact unica (corto k _) g (prepara q).1 h (direccion q)

end CodexBElMapaLeeElCaminoInverso
#print axioms CodexBElMapaLeeElCaminoInverso.cancela
#print axioms CodexBElMapaLeeElCaminoInverso.coordenada
#print axioms CodexBElMapaLeeElCaminoInverso.destino
#print axioms CodexBElMapaLeeElCaminoInverso.prepara
#print axioms CodexBElMapaLeeElCaminoInverso.direccion
#print axioms CodexBElMapaLeeElCaminoInverso.lee
