import CodexBUnDestinoExactoEnSieteTercios

/- Codex B · R623. Las rachas tienen peso y fecha prefijados para cualquier destino unidad. El error aditivo en el destino sólo depende de la longitud. -/
namespace CodexBElMismoMargenParaBloquesEnteros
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Lote (L d w y R : ℕ) := ∃ x, 0<x ∧ ∀ i≤L, Acotado d w (x+i) y R

theorem acceso (L : ℕ) : ∃ s H, ∀ y, y%3≠0 → Lote L H s y (3^s) := by
  obtain ⟨W,a⟩ := franjas L
  obtain ⟨H,f⟩ := a (W+1) (by omega)
  refine ⟨W+1,H,fun y u=>?_⟩
  obtain ⟨t,h⟩ := f H le_rfl _ (by simpa using resto u (by omega : 0<W+1) 0 :
    (y%3^(W+1))%3≠0) (Nat.mod_lt _ (by positivity))
  let q := y/3^(W+1)
  refine ⟨2^H*q+t,by have := h.1;omega,fun i p=>?_⟩
  have b := h.2.2 _ p q
  unfold q at b
  rw [Nat.div_add_mod] at b
  rw [add_assoc]
  exact simple b le_rfl

theorem junta_lote (g : Lote L H s v R) (f : Acotado d w v y (4*coste)) (h : 7*w≤3*d) :
    Lote L (H+d) (s+w) y (R+4*coste) := by
  have k : 3^w≤2^d := by
    calc
      3^w ≤ (2^2)^w := Nat.pow_le_pow_left (by decide) _
      _ ≤ 2^d := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have r : 3^w*R+2^d*(4*coste)≤2^d*(R+4*coste) := by
    rw [mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ k) _
  obtain ⟨x,a,m⟩ := g
  exact ⟨x,a,fun _ p=>compone (m _ p) f r⟩

def Uniforme (L W C R : ℕ) := ∀ w≥W, ∀ d, 7*w+C≤3*d →
  ∀ y, y%3≠0 → Lote L d w y R

theorem uniforme (L : ℕ) : ∃ W C R, Uniforme L W C R := by
  obtain ⟨s,H,g⟩ := acceso L
  refine ⟨s,105+3*H,3^s+4*coste,fun w p d b y u=>?_⟩
  obtain ⟨v,h,r⟩ := exacto u (by omega : 7*(w-s)+105≤3*(d-H))
  have e := junta_lote (g v h) r (by omega)
  rwa [Nat.add_sub_of_le (by omega : H≤d),Nat.add_sub_of_le p] at e

end CodexBElMismoMargenParaBloquesEnteros
#print axioms CodexBElMismoMargenParaBloquesEnteros.acceso
#print axioms CodexBElMismoMargenParaBloquesEnteros.junta_lote
#print axioms CodexBElMismoMargenParaBloquesEnteros.uniforme
