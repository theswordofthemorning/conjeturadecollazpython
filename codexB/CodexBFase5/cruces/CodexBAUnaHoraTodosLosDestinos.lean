import CodexBDosOrdenesDeLosLimites

/- Codex B · R479. Una sola fecha y un solo peso en cada subfamilia bastan para visitar todos los naturales no divisibles por tres. No se presupone ningún destino final. -/
namespace CodexBAUnaHoraTodosLosDestinos
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBElPrecioDeUnCicloDesconocido (Periodico invierte)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico)
open CodexBLasUvesQueYaExistenEnLaVentana (vistas tiempo)
open CodexBLasSalidasSonLaCapaNueva (puntos Alcance antes inclusion suma capa fecha)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
open CodexBElMaximoEnUnaSolaProgresion (serie fila)
open CodexBVentanaTernaria (largo)
open CodexBUnImparEnFechaFija (Ajuste recorre)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def Banda (a b h x : ℕ) := ∃ n, alza a b h n=x
def espera (q r : ℕ) := max (largo q) (Nat.log 2 (3*r)+2)
def hora (a b h : ℕ) := D b+espera (Q a b h) (A a b)

theorem prepara (u : z%3≠0) (p : espera q r≤L) :
    ∃ n, iterar L (r+3^q*n)=z ∧ peso L (r+3^q*n)=1 := by
  obtain ⟨l,t⟩ := max_le_iff.mp p
  have f : 3*r≤2^(L-1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) (3*r)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show largo q-1≤L-1 by omega)
  have e : 2^L=2^(L-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have v : 3*r+2^(largo q-1)≤2^L*z :=
    (show 3*r+2^(largo q-1)≤2^L by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨n,k,h,w⟩ := CodexBUnImparEnFechaFija.existe u v
  exact ⟨n,recorre w (h.trans_le l)⟩

theorem todos (a b h : ℕ) (u : z%3≠0) (l : hora a b h≤k) :
    ∃ n, iterar k (alza a b h n)=z ∧ peso k (alza a b h n)=peso (D b) a+1 := by
  unfold hora at l
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (by omega : D b≤k)
  obtain ⟨n,e,v⟩ := prepara u (by omega : espera (Q a b h) (A a b)≤L)
  refine ⟨n,?_⟩
  rw [sumar,Cota.sumaPeso,(cabecera ..).1,(cabecera ..).2,e,v]
  exact ⟨rfl,rfl⟩

theorem siguiente (u : z%3≠0) : T z%3≠0 := by
  unfold T
  split <;> omega

theorem unidad (p : viajero x) (g : 0<k) : iterar k x%3≠0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have t := (CodexBCopiaSimultanea.impar p).2.2.1
      rw [paso,iterar,t]
      decide
    | succ k => rw [paso];exact siguiente (ih (by omega))

theorem viaja (p : viajero a) (u : Banda a b h x) : viajero x := by
  obtain ⟨n,rfl⟩ := u
  exact fila p (2^b*3^h) n

theorem rango (p : viajero a) (l : hora a b h≤k) :
    (∃ x, Banda a b h x ∧ iterar k x=z) ↔ z%3≠0 := by
  constructor
  · rintro ⟨x,u,rfl⟩
    exact unidad (viaja p u) (by unfold hora D at l;omega)
  intro e
  obtain ⟨n,t,_⟩ := todos a b h e l
  exact ⟨_,⟨n,rfl⟩,t⟩

end CodexBAUnaHoraTodosLosDestinos
#print axioms CodexBAUnaHoraTodosLosDestinos.prepara
#print axioms CodexBAUnaHoraTodosLosDestinos.todos
#print axioms CodexBAUnaHoraTodosLosDestinos.siguiente
#print axioms CodexBAUnaHoraTodosLosDestinos.unidad
#print axioms CodexBAUnaHoraTodosLosDestinos.viaja
#print axioms CodexBAUnaHoraTodosLosDestinos.rango
