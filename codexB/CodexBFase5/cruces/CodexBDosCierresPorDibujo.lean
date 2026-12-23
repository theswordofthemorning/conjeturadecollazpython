import CodexBPuenteConExtremos

/- Codex B · Con un mismo prefijo arbitrario se puede cerrar
   en un mismo tiempo, eligiendo el sentido y un factor mínimo
   para cada vuelta, incluso si después se llega a uno. -/
namespace CodexBDosCierresPorDibujo
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBRedFuncional (mantiene)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo inicio relojes)
open CodexBCongruenciaDeTramos (espejo junta recorta)
open CodexBVueltaDeUves (Vueltas una lectura antes)
open CodexBCuantasVueltas (Justas)
open CodexBDosSignosParaElCentro (Signo)
open CodexBPuenteConExtremos (plazo signos Todos)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y d b n j : ℕ}
set_option maxHeartbeats 1350000

theorem tramo (h : Vueltas x d n) (l : j≤n) : Trazo x (sigue^[j*d] x) d := by
  induction j with
  | zero => rw [zero_mul];exact fun _ _=>rfl
  | succ j ih =>
    intro i a
    have u := lectura.mp h (i+j*d) (by
      have t := Nat.mul_le_mul_right d l
      rw [Nat.succ_mul] at t
      omega)
    have e := ih (by omega) i a
    rw [←Function.iterate_add_apply] at e ⊢
    rw [Nat.succ_mul,←add_assoc]
    exact e.trans u

theorem cierra (p : viajero w) (m r : ℕ) (a : b≤1) :
    ∃ x d, viajero x ∧ m<d ∧ Trazo w x m ∧ Vueltas x d 0 ∧
    reloj x d=plazo (reloj w m) 0 r ∧ Todos x d r b := by
  obtain ⟨x,d,g,h,t,f,l,s⟩ := signos p p m 0 r a
  rw [reloj] at l
  exact ⟨x,m+d,g,by omega,t,una.mpr ((inicio t).symm.trans (inicio f).symm),l,s⟩

def EnCadaVuelta (y d r b n : ℕ) :=
  ∀ i≤n, Signo (punta (sigue^[i*d] y)) (punta (sigue^[(i+1)*d] y)) r b

theorem por_vueltas {r : ℕ} (q : viajero y) (h : Trazo x y d)
    (s : Todos x d r b) (v : Vueltas y d n) : EnCadaVuelta y d r b n := by
  intro i l
  rw [Nat.succ_mul,add_comm (i*d) d,Function.iterate_add_apply]
  exact s _ (mantiene q _).1 (junta h (tramo v l))

theorem hasta_uno (p : viajero w) (m r : ℕ) (a : b≤1) :
    ∃ x d, viajero x ∧ m<d ∧ Trazo w x m ∧ Vueltas x d 0 ∧
      reloj x d=plazo (reloj w m) 0 r ∧ Todos x d r b ∧
      ∀ n B N, ∃ y j, viajero y ∧ B<y ∧ N<j ∧ iterar j y=1 ∧
        Trazo w y m ∧ Trazo x y d ∧ Justas y d n ∧ EnCadaVuelta y d r b n := by
  obtain ⟨x,d,g,h,t,f,l,s⟩ := cierra p m r a
  refine ⟨x,d,g,h,t,f,l,s,fun n B N=>?_⟩
  obtain ⟨y,j,u,k,q,c,e,o⟩ := CodexBTrasLasVueltas.alcanza g (by omega) f
    (show 1%3≠0 by decide) n B N
  exact ⟨y,j,q,u,k,o,junta t (recorta c h.le),c,e,por_vueltas q c s e.1⟩

end CodexBDosCierresPorDibujo
#print axioms CodexBDosCierresPorDibujo.tramo
#print axioms CodexBDosCierresPorDibujo.cierra
#print axioms CodexBDosCierresPorDibujo.por_vueltas
#print axioms CodexBDosCierresPorDibujo.hasta_uno
