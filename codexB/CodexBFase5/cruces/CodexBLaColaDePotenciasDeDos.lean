import CodexBElMismoMargenParaBloquesEnteros

/- Codex B · R624. Reservar las últimas divisiones por dos fuerza la primera llegada y reduce el error relativo sin cambiar los pesos. -/
namespace CodexBLaColaDePotenciasDeDos
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBTrazo (Trazo junta)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBElSaldoDeImparesAlLlegarAUno (altura saldo traza cruce)
open CodexBLaDesigualdadDeDosRecorridos (intervalo)
open CodexBUnaMarcaQueBajaAlDuplicar (reloj)
open CodexBElErrorDependeDeLosPares (peso_le)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
open CodexBTodosLosColoresBajoCadaPrefijo (coloca)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBLaPruebaDeUnBloqueInverso (Bloque HayBloque)
open CodexBSietePasosPorCadaTresImpares (inverso)
open CodexBDelCocienteAUnaFilaDeViajeros (Fila dobles fila resto)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
open CodexBLaPrimeraLlegadaTieneHorario (Primera Racha llega unica)
open CodexBLaDemoraSobreElLogaritmo (bits precisa)
open CodexBUnErrorAbsolutoAlRetroceder (Acotado simple compone coste cuarto guarda)
open CodexBAjustarLaDuracionDelBloqueInverso (ultimo rellena)
open CodexBUnDestinoExactoEnSieteTercios (exacto)
open CodexBElMismoMargenParaBloquesEnteros (Lote Uniforme uniforme)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def PrimeraConPeso (w d x : ℕ) := Primera x d ∧ peso d x=w

theorem final (a : Trazo d w x (2^k)) (p : 2≤k) : PrimeraConPeso w (d+k) x := by
  have u := dobles k 1
  rw [mul_one] at u
  have v := junta a u
  rw [add_zero] at v
  refine ⟨⟨v.1,fun i b g=>?_⟩,v.2⟩
  rcases le_total i d with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have z := a.1
    rw [sumar,g] at z
    have f := CodexBTodaEntradaAUnaEsUnaUveReal.pequena t
    have q := Nat.pow_le_pow_right (by decide : 0<2) p
    omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sumar,a.1] at g
  have r := (intervalo (2^k) l).1
  rw [g,mul_one] at r
  have o : 2^k≤2^l := (Nat.le_mul_of_pos_left _ (by positivity)).trans r
  have s := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp o
  omega

def Calendario (L w D d R : ℕ) :=
  ∃ x, 0<x ∧ ∀ i≤L, PrimeraConPeso w D (x+i) ∧
    3^w*(x+i)≤2^D ∧ 2^D≤3^w*(x+i)+2^d*R

theorem levanta (f : Uniforme L W C R) (p : W≤w) (g : 7*w+C≤3*d) (t : d+2≤D) :
    Calendario L w D d R := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (by omega : d≤D)
  have b : (2^k)%3≠0 := by
    simpa using CodexBPasoTernario.unidad 1 (by decide) k
  obtain ⟨x,q,e⟩ := f w p d g _ b
  refine ⟨x,q,fun i u=>?_⟩
  obtain ⟨a,r⟩ := e i u
  have z := (intervalo (x+i) d).1
  rw [a.1,a.2,←pow_add] at z
  rw [←pow_add] at r
  rw [h]
  exact ⟨final a (by omega),z,r⟩

end CodexBLaColaDePotenciasDeDos
#print axioms CodexBLaColaDePotenciasDeDos.final
#print axioms CodexBLaColaDePotenciasDeDos.levanta
