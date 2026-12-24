import CodexBAvocetasUnaSolaBajadaLiberaLaFirma

/- Codex B · R1186 · Avocetas. Cada altura nueva gasta dieciséis veces el plazo de la lista más diecisiete veces la altura. Se obtiene una cota conjunta cuadrática en la altura y lineal en el plazo. -/
namespace CodexBAvocetasElPlazoDeLaListaDeFirmas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnBordeNoTieneVecina (recorta)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres)
open CodexBAvocetasSeDuplicaLaFranja (Tramo)
open CodexBAvocetasLaInduccionPorAlturas (Pares dobla)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto sigue)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una avanza cambia)
open CodexBAvocetasUnSoloRepartoEnLaMismaAltura (cita)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj arriba)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasTrasladarLaParejaAlta (Alta columna mueve ligera baja)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision (tablero)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste orden techo pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo anteriores)
open CodexBAvocetasReunionOEntradaEnElCiclo (Alternativa delante despues duplica)
open CodexBAvocetasUnaSolaBajadaLiberaLaFirma (salida alternativa)

def total (q : ℕ) : ℕ → ℕ
  | 0 => 80
  | d+1 => if d+1≤7 then 80 else total q d+(d+1)+16*(q+(d+1))

theorem formula (d q : ℕ) :
    2*total q d=160+(d-7)*(32*q+17*(d+8)) := by
  induction d with
  | zero => rw [total];simp
  | succ d ih =>
    rw [total]
    split
    next l => rw [Nat.sub_eq_zero_of_le l,zero_mul,add_zero]
    next l =>
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7≤d)
      rw [show 7+u-7=u by omega] at ih
      rw [show 7+u+1-7=u+1 by omega]
      linear_combination ih

theorem llegada (h : Lista d q) : Tramo Final (2^(d+1)) (total q d) := by
  induction d with
  | zero => exact fun i p l=>inicial i p (by omega)
  | succ d ih =>
    rw [total]
    split
    next v =>
      have z : 2^(d+1+1)≤256 :=
        Nat.pow_le_pow_right (by decide) (by omega : d+1+1≤8)
      exact fun i p l=>inicial i p (l.trans_le z)
    next v =>
      have f := ih (anteriores h (by omega))
      have g := alternativa f h
      have j : Tramo Final (2^(d+1)) (total q d+(d+1)) :=
        fun i p l=>creciente (by omega) (f i p l)
      exact duplica g (by omega) (by omega) j

theorem superior (h : Lista d q) : Nivel (Una (total q d+d+q+1)) (2^d) := by
  have v : Tramo Final (2^d) (total q d) :=
    fun i p l=>llegada h _ p (l.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have f := alternativa v h
  intro i p l
  rcases f i p l with a|⟨a,b⟩
  · exact amplia a (by omega)
  exact amplia (cita a b) (by omega)

theorem camino (h : Lista d q) (p : 0<n) (v : n<2^(d+1)) :
    ∃j, 2*j≤162+(d-7)*(32*q+17*(d+8)) ∧ iterar j n=1 := by
  obtain ⟨j,l,g⟩ := a_uno (llegada h n p v)
  have := formula d q
  exact ⟨j,by omega,g⟩

end CodexBAvocetasElPlazoDeLaListaDeFirmas
#print axioms CodexBAvocetasElPlazoDeLaListaDeFirmas.formula
#print axioms CodexBAvocetasElPlazoDeLaListaDeFirmas.llegada
#print axioms CodexBAvocetasElPlazoDeLaListaDeFirmas.superior
#print axioms CodexBAvocetasElPlazoDeLaListaDeFirmas.camino
