import CodexBDosSalidasRecurrentes

/- Codex B · No se presupone que haya pocos ciclos. Para un tope
   dado bastan dos veces ese número de aristas. Dos viajeros
   periódicos que comparten esa lectura son el mismo. -/
namespace CodexBInventarioDeCiclos
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue)
open CodexBResiduoDeLaUve (uve)
open CodexBTramosDeUves (Trazo)
open CodexBCongruenciaDeTramos (recorta)
open CodexBMapaRecurrente
open CodexBEnsayoDeCierre (Cierra unica)
open CodexBRedFuncional (mantiene)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y b d e i j m n N K : ℕ}
set_option maxHeartbeats 1350000

def lista (K : ℕ) := {x | viajero x ∧ ∃ d, 0<d ∧ d≤K ∧ sigue^[d] x=x}

theorem transfiere (q : viajero y) (a : 0<d) (f : sigue^[d] x=x)
    (c : 0<e) (g : sigue^[e] y=y) (h : Trazo x y (d+e)) :
    sigue^[d] y=y := by
  apply (CodexBLimiteDelBucle.periodo q a).mp
  have r : Function.IsPeriodicPt sigue e y := g
  intro j
  have t := Nat.mod_lt j c
  rw [←r.iterate_mod_apply j,add_comm j,Function.iterate_add_apply,←r.iterate_mod_apply j,
    ←Function.iterate_add_apply,add_comm d,←h _ (by omega),←h _ (by omega),
    Function.iterate_add_apply,f]

theorem separa (p : x∈lista K) (q : y∈lista K) (h : Trazo x y (K+K)) : x=y := by
  obtain ⟨u,d,a,l,f⟩ := p
  obtain ⟨v,e,c,r,g⟩ := q
  have t := transfiere v a f c g (recorta h (by omega))
  have z : Cierra x d x := ⟨u,fun _ _=>rfl,f⟩
  have b : Cierra x d y := ⟨v,recorta h (by omega),t⟩
  exact CodexBResiduoDeLaUve.inyectiva u v ((unica u a z).trans (unica u a b).symm)

theorem inyectiva (K : ℕ) : Set.InjOn (fun w=>casilla w (K+K)) (lista K) :=
  fun _ p _ q h=>separa p q (casilla_vale p.1 q.1 h)

theorem finita (K : ℕ) : (lista K).Finite :=
  (Set.finite_univ.subset (Set.subset_univ _)).of_finite_image (inyectiva K)

theorem cantidad (K : ℕ) : (lista K).ncard≤techo (K+K) := by
  have t := Set.ncard_le_ncard_of_injOn (t:=Set.univ) _ (fun _ _=>Set.mem_univ _) (inyectiva K)
  simpa using t

theorem cola (p : viajero w) : Cola w K → ∃ i, sigue^[i] w∈lista K := by
  intro h
  obtain ⟨i,d,l,t,g⟩ := h
  exact ⟨i,(mantiene p i).1,d,l,t,g⟩

end CodexBInventarioDeCiclos
#print axioms CodexBInventarioDeCiclos.transfiere
#print axioms CodexBInventarioDeCiclos.separa
#print axioms CodexBInventarioDeCiclos.finita
#print axioms CodexBInventarioDeCiclos.cantidad
#print axioms CodexBInventarioDeCiclos.cola
