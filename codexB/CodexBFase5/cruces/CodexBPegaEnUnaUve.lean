import CodexBTrasLasVueltas
import CodexBReduccionPorVueltas

/- Codex B · Se pueden pegar tramos por un extremo común del mapa.
   El origen que realiza la mezcla se elige al final. Un camino de
   etiquetas admisibles dos a dos se realiza entero. -/
namespace CodexBPegaEnUnaUve
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve (M uve eleva mantiene salida)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo total realiza inicio extiende)
open CodexBCongruenciaDeTramos (puntas espejo junta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y z d k n : ℕ}
set_option maxHeartbeats 1400000

theorem sobre (p : viajero x) (q : viajero y) (e : uve x=uve y) (k n : ℕ) :
    ∃ b, Trazo (eleva x (3^k*b)) y n := by
  have a : punta x ≡ punta y [MOD M] := e
  obtain ⟨r,_,t⟩ := CodexBDosOrdenesUnPeso.fija
    (show 0<2^reloj y n by positivity) ((show Nat.Coprime 3 2 by decide).pow k _) (punta x/M) (punta y/M)
  refine ⟨r,espejo ((puntas q (mantiene p _)).mpr ?_)⟩
  rw [(salida p _).1]
  have u := (CodexBUnRestoBinario.quita (by unfold M;positivity) a (3^k*r) 0 (reloj y n)).mpr
    (by rw [add_comm,add_zero];exact t)
  rw [mul_zero,add_zero] at u
  exact u.symm

theorem pega (p : viajero w) (q : viajero y) (e : uve (sigue^[d] w)=uve y) (n : ℕ) :
    ∃ x, viajero x ∧ Trazo w x d ∧ Trazo (sigue^[d] x) y n := by
  obtain ⟨b,t⟩ := sobre (CodexBRedFuncional.mantiene p d).1 q e (total w d) n
  obtain ⟨h,u⟩ := realiza p d b
  exact ⟨_,mantiene p _,h,by rw [u];exact t⟩

def Arista (a b : ℕ) := ∃ x, viajero x ∧ uve x=a ∧ uve (sigue x)=b

theorem puede (a : ℕ → ℕ) (n : ℕ) (v : ∃ w, viajero w ∧ uve w=a 0)
    (h : ∀ i<n, Arista (a i) (a (i+1))) :
    ∃ w, viajero w ∧ ∀ i≤n, uve (sigue^[i] w)=a i := by
  induction n generalizing a with
  | zero =>
    obtain ⟨w,p,e⟩ := v
    exact ⟨w,p,fun i l=>by rw [show i=0 by omega];exact e⟩
  | succ n ih =>
    obtain ⟨x,p,r,s⟩ := h 0 (by omega)
    obtain ⟨y,q,f⟩ := ih (fun i=>a (i+1)) ⟨_,(CodexBUnaSalida.enlaza p).1,s⟩
      (fun i l=>h _ (by omega : i+1<n+1))
    have b : uve (sigue^[1] x)=uve y := s.trans (f 0 (by omega)).symm
    obtain ⟨w,g,c,t⟩ := pega p q b n
    refine ⟨w,g,?_⟩
    rintro (_|i) l
    · exact (inicio c).symm.trans r
    rw [Function.iterate_succ_apply]
    exact (t i (by omega)).trans (f i (by omega))

theorem siempre_dos (p : viajero w) :
    ∃ x, viajero x ∧ uve x=uve w ∧ uve (sigue x)≠uve (sigue w) := by
  refine ⟨_,mantiene p 1,CodexBResiduoDeLaUve.etiqueta p _,fun h=>?_⟩
  have u := CodexBDeUveAUve.obliga p h.symm
  have a := CodexBSeccionDeLaRed.tramo p
  have t := Nat.le_of_dvd (by decide : 0<1) u
  have b := Nat.pow_le_pow_right (by decide : 0<2) a.1
  omega

end CodexBPegaEnUnaUve
#print axioms CodexBPegaEnUnaUve.sobre
#print axioms CodexBPegaEnUnaUve.pega
#print axioms CodexBPegaEnUnaUve.puede
#print axioms CodexBPegaEnUnaUve.siempre_dos
