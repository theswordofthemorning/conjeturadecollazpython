import CodexBDosCierresPorDibujo

/- Codex B · R174. Dos salidas para cada grupo finito. Para
   ver ambas en el mismo recorrido basta una separación lineal
   en el tamaño de la lectura, incluso fijando las dos salidas. -/
namespace CodexBSalidasDeCualquierGrupo
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBRedFuncional (mantiene)
open CodexBResiduoDeLaUve (uve)
open CodexBRelojDeMarcas (reloj cotas)
open CodexBTramosDeUves (Trazo inicio)
open CodexBCongruenciaDeTramos (espejo junta recorta)
open CodexBPegaEnUnaUve (pega siempre_dos)
open CodexBMapaRecurrente (techo Distintas)
open CodexBPalabraDelDibujo (desplaza)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y w b d : ℕ}
set_option maxHeartbeats 1200000

theorem bifurca (p : viajero x) (b : ℕ) :
    ∃ y, viajero y ∧ Distintas x y b := by
  obtain ⟨z,q,h,u⟩ := siempre_dos (mantiene p b).1
  obtain ⟨y,g,t,r⟩ := pega p q h.symm 1
  refine ⟨y,g,t,fun l=>u ?_⟩
  have e := l (b+1) le_rfl
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
  exact ((r 1 le_rfl).symm).trans e.symm

theorem cota (b : ℕ) : 45*(b+1)+205≤techo b := by
  induction b with
  | zero => unfold techo CodexBResiduoDeLaUve.M;decide
  | succ b ih =>
    have a : techo (b+1)=techo b*2^45 := by
      rw [techo,techo,Nat.mul_succ,pow_add,mul_assoc]
    have t : techo b*2≤techo b*2^45 := Nat.mul_le_mul_left _ (by decide)
    omega

theorem pareja (p : viajero x) (q : viajero y) (b : ℕ) :
    ∃ w d, viajero w ∧ b+1<d ∧ d≤reloj x (b+1)+205 ∧ d≤techo b ∧
      Trazo x w (b+1) ∧ Trazo y (sigue^[d] w) (b+1) := by
  obtain ⟨w,k,g,l,t,h,e,_⟩ := CodexBPuenteConExtremos.incorpora (f:=fun _=>0)
    p q (b+1) (b+1) 0 (by simp)
  rw [CodexBVueltaDeUves.suma w (b+1+k),
    (CodexBTramosDeUves.relojes (mantiene g _).1 q h).1] at e
  have := (cotas g (b+1+k)).1
  have := (cotas p (b+1)).2
  have := cota b
  exact ⟨w,b+1+k,g,by omega,by omega,by omega,t,espejo h⟩

theorem dentro (a : Trazo x w (b+1)) (h : Trazo y (sigue^[d] w) (b+1))
    {v n : ℕ} (r : Trazo w v n) (t : d+(b+1)≤n) :
    Trazo x v (b+1) ∧ Trazo y (sigue^[d] v) (b+1) :=
  ⟨junta a (recorta r (by omega)),junta h (desplaza (recorta r t))⟩

end CodexBSalidasDeCualquierGrupo
#print axioms CodexBSalidasDeCualquierGrupo.bifurca
#print axioms CodexBSalidasDeCualquierGrupo.cota
#print axioms CodexBSalidasDeCualquierGrupo.pareja
#print axioms CodexBSalidasDeCualquierGrupo.dentro
