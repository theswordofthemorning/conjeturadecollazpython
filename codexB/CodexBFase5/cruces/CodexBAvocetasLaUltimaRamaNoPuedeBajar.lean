import CodexBAvocetasElMargenDeCuatroParaLasImpares

/- Codex B · R1182 · Avocetas. Si la rama tres entra debajo del corte antes de terminar la palabra, la dos entra con ella. Resistir obliga a un peso alto en cada prefijo. -/
namespace CodexBAvocetasLaUltimaRamaNoPuedeBajar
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

def Resiste (d i : ℕ) := ∀k≤d, 2^d≤ iterar k (i+2^d*3)

theorem orden (l : k≤d) :
    iterar k (i+2^d*2)< iterar k (i+2^d*3) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc,mul_assoc,(alzar ..).1,(alzar k i ..).1]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)) (by positivity)) _

theorem techo (u : i<2^d) (l : k≤d) :
    iterar k (i+2^d*3)<3^(peso k i)*(4*2^(d-k)) := by
  have a := CodexBAvocetasRecortarElIndice.suelo k (i+2^d*3)
  have h : (i+2^d*3)/2^k<4*2^(d-k) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^k)).mpr
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel l]
    omega
  have z : peso k (i+2^d*3)=peso k i := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [pow_add,mul_assoc,(alzar ..).2]
  rw [z] at a
  exact lt_of_lt_of_le a (Nat.mul_le_mul_left _ h)

theorem pesado (u : i<2^d) (v : Resiste d i) (l : k≤d) :
    2^k<4*3^(peso k i) := by
  have b : 2^k*2^(d-k)<4*3^(peso k i)*2^(d-k) := by
    rw [←pow_add,Nat.add_sub_of_le l,mul_comm 4,mul_assoc]
    exact lt_of_le_of_lt (v k l) (techo u l)
  exact Nat.lt_of_mul_lt_mul_right b

theorem fuerte (f : Firma d i w y) (v : Resiste d i) : 2^d<4*3^w := by
  have h := v d le_rfl
  rw [baja f] at h
  have l := limite f
  omega

end CodexBAvocetasLaUltimaRamaNoPuedeBajar
#print axioms CodexBAvocetasLaUltimaRamaNoPuedeBajar.orden
#print axioms CodexBAvocetasLaUltimaRamaNoPuedeBajar.techo
#print axioms CodexBAvocetasLaUltimaRamaNoPuedeBajar.pesado
#print axioms CodexBAvocetasLaUltimaRamaNoPuedeBajar.fuerte
