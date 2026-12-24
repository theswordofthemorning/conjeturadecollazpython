import CodexBUnRectanguloEnteroAUnaMismaFecha

/- Codex B · R529. Se pueden elegir tantos prefijos consecutivos como se desee que, hasta cualquier corte fijado de antemano, lleven todas sus continuaciones al mismo punto y con idéntico peso. -/
namespace CodexBLaCopiaCompletaHastaCualquierAltura
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta)
open CodexBTodasLasClasesEnCadaLinea (linea color positiva)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBTrazo (Trazo)
open CodexBCopiasEnProgresion (quita)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana Franja franjas cabe levanta)
open CodexBDosPotenciasCasiIguales (cerca)
open CodexBAUnaHoraTodosLosDestinos (prepara)
open CodexBUnSufijoBinarioEsUnSufijoTernario (borra escribe)
open CodexBLaMismaPreguntaEnDosBases (Binarios Ternarios guarda observa simetria)
open CodexBLaIgualdadPasaATodasLasEscalasMixtas (Escala producto par)
open CodexBDosPeriodosEnElMismoIntervalo (Periodo junta)
open CodexBLasCuatroEscalasDelPuente (marco variable_grande longitud)
open CodexBLaDiferenciaPersisteConPesoFijo (Distingue franja)
open CodexBDosPrefijosEnCualquierProgresion (Separa tramos)
open CodexBTodasLasFilasSonDistintas (Perfil inyectiva)
open CodexBUnRectanguloEnteroAUnaMismaFecha (Cuadro cuadro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Copia (a m j N K d w y : ℕ) :=
  ∀ i≤N, ∀ k≤K, ∀ t<2^k,
    Trazo (d-(K-k)) w (linea a m (2^k*(j+i)+t)) y

theorem borra_ceros (v : e≤d) (f : Trazo d w (2^e*x) y) :
    Trazo (d-e) w x y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le v
  unfold Trazo at f
  rw [sumar,Cota.sumaPeso,quita,CodexBUnImparEnFechaFija.ceros,zero_add] at f
  rw [Nat.add_sub_cancel_left]
  exact f

theorem levanta_linea (g : k≤K) (h : t<2^k) (a m u : ℕ) :
    ∃ z≤(a+m)*2^K, 2^(K-k)*linea a m (2^k*u+t)=m*2^K*u+z := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_sub_cancel_left,pow_add]
  refine ⟨2^e*(a+m*t),?_,by unfold linea;ring⟩
  have v : a+m*t≤(a+m)*2^k := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ h.le)
  convert Nat.mul_le_mul_left (2^e) v using 1;ring

theorem recorta (v : K≤d) (g : Cuadro (m*2^K) ((a+m)*2^K) N j d w y) :
    Copia a m j N K d w y := by
  intro i l k h t u
  apply borra_ceros (by omega : K-k≤d)
  obtain ⟨z,c,e⟩ := levanta_linea h u a m (j+i)
  rw [e]
  exact g i l z c

theorem arboles (v : x%3≠0) (u : 0<m) (e : 0<r) (a N K M : ℕ) :
    ∃ k, ∃ w≥M, ∃ H, ∀ d≥H, ∃ j, Ventana r d j ∧ Ventana r d (j+N) ∧
      Copia a m j N K d w (2^k*x) := by
  obtain ⟨k,_,w,t,H,f⟩ := cuadro v (Nat.mul_pos u (show 0<2^K by positivity)) e
    ((a+m)*2^K) N 0 M
  refine ⟨k,w,t,max H K,fun d s=>?_⟩
  obtain ⟨j,c,g,l⟩ := f d (by omega)
  exact ⟨j,c,g,recorta (by omega) l⟩

end CodexBLaCopiaCompletaHastaCualquierAltura
#print axioms CodexBLaCopiaCompletaHastaCualquierAltura.borra_ceros
#print axioms CodexBLaCopiaCompletaHastaCualquierAltura.levanta_linea
#print axioms CodexBLaCopiaCompletaHastaCualquierAltura.recorta
#print axioms CodexBLaCopiaCompletaHastaCualquierAltura.arboles
