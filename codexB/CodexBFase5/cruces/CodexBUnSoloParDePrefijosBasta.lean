import CodexBLasCuatroEscalasDelPuente

/- Codex B · R521. Si dos prefijos distintos admiten las mismas continuaciones binarias no nulas en una sola clase positiva, se sigue Collatz. Lo mismo vale para las continuaciones ternarias con último trito no nulo. -/
namespace CodexBUnSoloParDePrefijosBasta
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem periodos (l : 0<q) (g : Binarios x p (p+q)) :
    ∃ s>0, ∃ r>0, ∀ H, ∃ k≥H, Periodo (color 1 3 x) (2^k*r) (2^k*(r+1)) s := by
  obtain ⟨a,c,r,U,v,j,e,t,w,f,u⟩ := marco p q
  refine ⟨c*q,Nat.mul_pos v l,r,j,fun H=>?_⟩
  obtain ⟨k,h,m,d,b⟩ := variable_grande (by omega : 0<U) H
  have z : (2^k).Coprime (3^m) := ((show Nat.Coprime 2 3 by decide).pow_left k).pow_right m
  have m1 := Nat.mul_le_mul_left (2^k) w
  have m2 := b.trans (Nat.mul_le_mul_left (3^m) u)
  have y := CodexBUnPeriodoDeDosCopiasSolapadas.comun g e t
    (CodexBLaIgualdadPasaATodasLasEscalasMixtas.dos k)
    (CodexBLaIgualdadPasaATodasLasEscalasMixtas.tres m)
    d z m1 m2 (longitud d f)
  exact ⟨k,h,fun i o iU=>y i o
    (iU.trans_le (Nat.mul_le_mul_left (2^k) (by omega : r+1≤U)))⟩

theorem basta (l : 0<x) (v : 0<q) (t : Binarios x p (p+q)) : Collatz := by
  by_contra z
  obtain ⟨s,h,r,g,f⟩ := periodos v t
  obtain ⟨H,e⟩ := CodexBNingunPrefijoDecideLaClase.dos z l (by decide : 0<3) g h 1 0
  obtain ⟨k,w,b⟩ := f H
  obtain ⟨i,j,u,o,a,d,y⟩ := e k w 0
  have c := junta b u.1 u.2 o.1 o.2 (a.trans d.symm)
  exact (y 0 le_rfl).2 (c.mp (y 0 le_rfl).1)

theorem rigidez (l : 0<x) (h : p≠q) (t : Binarios x p q) : Collatz := by
  rcases lt_or_gt_of_ne h with g|g
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le g.le
    exact basta l (by omega) t
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le g.le
  exact basta l (by omega) (simetria t)

theorem binaria (l : 0<x) (h : p≠q) : Collatz ↔ Binarios x p q := by
  refine ⟨fun f d i v _=>?_,rigidez l h⟩
  exact iff_of_true (todos f l (by omega)) (todos f l (by omega))

theorem ternaria (l : 0<x) (h : p≠q) : Collatz ↔ Ternarios x p q :=
  (binaria l h).trans (CodexBLaMismaPreguntaEnDosBases.dos x p q)

theorem un_par (l : 0<x) : Collatz ↔ ∃ p q, p≠q ∧ Binarios x p q := by
  refine ⟨fun f=>⟨1,2,by decide,(binaria l (by decide : 1≠2)).mp f⟩,?_⟩
  rintro ⟨p,q,h,t⟩
  exact rigidez l h t

end CodexBUnSoloParDePrefijosBasta
#print axioms CodexBUnSoloParDePrefijosBasta.periodos
#print axioms CodexBUnSoloParDePrefijosBasta.basta
#print axioms CodexBUnSoloParDePrefijosBasta.rigidez
#print axioms CodexBUnSoloParDePrefijosBasta.binaria
#print axioms CodexBUnSoloParDePrefijosBasta.ternaria
#print axioms CodexBUnSoloParDePrefijosBasta.un_par
