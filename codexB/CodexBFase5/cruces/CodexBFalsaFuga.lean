import CodexBSalidasDeCualquierGrupo

/- Codex B · La bifurcación recurrente es una condición en un
   único natural. Cualquier número finito de apariciones de la
   misma pareja, con la misma separación, es compatible con el uno. -/
namespace CodexBFalsaFuga
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo)
open CodexBCongruenciaDeTramos (junta recorta)
open CodexBMapaRecurrente (techo Distintas)
open CodexBSalidasDeCualquierGrupo (bifurca pareja dentro)
open CodexBDosCierresPorDibujo (tramo hasta_uno)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y b d h : ℕ}
set_option maxHeartbeats 1400000

def Muchas (x y b d h : ℕ) :=
  ∀ R B N, ∃ z j i, viajero z ∧ B<z ∧ iterar j z=1 ∧ N < i ∧
    ∀ a≤R, Trazo x (sigue^[i+a*h] z) (b+1) ∧ Trazo y (sigue^[i+a*h+d] z) (b+1)

theorem simula (p : viajero x) (q : viajero y) (b : ℕ) :
    ∃ d h, b+1<d ∧ d≤reloj x (b+1)+205 ∧ d≤techo b ∧ d+b+1<h ∧ Muchas x y b d h := by
  obtain ⟨w,d,g,l,u,f,t,r⟩ := pareja p q b
  obtain ⟨v,h,_,k,_,_,_,_,a⟩ := hasta_uno g (d+(b+1)) 0 (show 1≤1 by decide)
  refine ⟨d,h,l,u,f,by omega,fun R B N=>?_⟩
  obtain ⟨z,j,c,s,_,e,m,_,o,_⟩ := a (N+1+R) B 0
  have v₀ : N<(N+1)*h := by
    exact (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨z,j,(N+1)*h,c,s,e,v₀,fun i hi=>?_⟩
  have a₀ := tramo o.1 (show N+1+i≤N+1+R by omega)
  rw [add_mul] at a₀
  rw [add_comm _ d,Function.iterate_add_apply sigue d]
  exact dentro t r (junta m (recorta a₀ k.le)) le_rfl

theorem para_cada_grupo (p : viajero x) (b : ℕ) :
    ∃ y d h, viajero y ∧ Distintas x y b ∧ b+1<d ∧ d≤techo b ∧ d+b+1<h ∧
    Muchas x y b d h := by
  obtain ⟨y,q,t⟩ := bifurca p b
  obtain ⟨d,h,l,_,f,k,a⟩ := simula p q b
  exact ⟨y,d,h,q,t,l,f,k,a⟩

theorem sin_fecha_uniforme (p : viajero x) (b B N : ℕ) :
    ∃ z j, viajero z ∧ B<z ∧ iterar j z=1 ∧ ¬CodexBMapaRecurrente.Paso z b N := by
  obtain ⟨_,d,_,_,⟨t,f⟩,l,u,_,a⟩ := para_cada_grupo p b
  obtain ⟨z,j,i,q,v,s,e,g⟩ := a 0 B N
  obtain ⟨r,h⟩ := g 0 le_rfl
  rw [zero_mul,add_zero] at r h
  refine ⟨z,j,q,v,s,fun m=>f ?_⟩
  have c := junta (CodexBCongruenciaDeTramos.espejo (recorta r (Nat.le_succ _))) (junta t (recorta h (Nat.le_succ _)))
  exact junta r (junta (m i (i+d) e.le (by omega) (by omega) c) (CodexBCongruenciaDeTramos.espejo h))

end CodexBFalsaFuga
#print axioms CodexBFalsaFuga.simula
#print axioms CodexBFalsaFuga.para_cada_grupo
#print axioms CodexBFalsaFuga.sin_fecha_uniforme
