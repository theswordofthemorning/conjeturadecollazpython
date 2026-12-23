import CodexBEscalaParaLosRegresos

/- Codex B · R234. Dos apariciones del mismo dibujo en orden
   temporal, la segunda a mayor altura. Entre ellas se siguen
   exclusivamente enlaces reales de la misma trayectoria. -/
namespace CodexBMismoDibujoMasArriba
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo cuenta mantiene)
open CodexBCincoPorCuatro (cantidad indice finito)
open CodexBPresupuestoDeColores (plazo Baja cobra)
open CodexBEscalaParaLosRegresos (nivel escala orden paso baja)
open CodexBCircuitosSinLimiteDeLetras (Escapa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x b D N i d : ℕ}
set_option maxHeartbeats 1400000

def Minimo (x : ℕ) := ∀ j, x≤U^[j] x
def Sube (x b d : ℕ) := 0<d ∧ Dibujo x (U^[d] x) b ∧ x<U^[d] x
def Plazo (x b N : ℕ) := ∃ i d, i+d≤N ∧ Sube (U^[i] x) b d

theorem distancia (h : Sube x b d) (p : Sitio x) :
    x+9*2^tiempo x b ≤ U^[d] x := by
  have e := CodexBMismoViajeEnCincoLetras.separa p (mantiene p d) h.2.1 h.2.2.ne
  rw [Nat.dist_eq_sub_of_le h.2.2.le] at e
  have := h.2.2
  omega

theorem orden_real (p : Sitio x) (h : ¬Plazo x b N)
    (i j : ℕ) (a : i<j) (g : j≤N) (q : indice (U^[i] x) b = indice (U^[j] x) b) :
    U^[j] x≤U^[i] x := by
  by_contra! f
  apply h
  refine ⟨i,j-i,by omega,by omega,?_⟩
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel a.le]
  exact ⟨(finito (mantiene p i) (mantiene p j)).mp q,f⟩

theorem ascenso (p : Sitio x) (u : Minimo x) (s : plazo (cantidad b) D≤N)
    (h : ∀ i d, 0<d → d≤cantidad b → i+d≤N →
      U^[d] (U^[i] x)≤U^[i] x → nivel D (U^[d] (U^[i] x))<nivel D (U^[i] x)) :
    Plazo x b N := by
  by_contra t
  let c (i : ℕ) := indice (U^[i] x) b
  let r (i : ℕ) := nivel D (U^[i] x)-nivel D x
  have a : r 0=0 := by simp [r]
  have g (i : ℕ) : r (i+1)≤r i+D := by
    have v := paso D (mantiene p i)
    unfold r
    rw [Function.iterate_succ_apply']
    omega
  have w : Baja c r N := by
    intro i j v l e
    exact Nat.sub_le_sub_right (orden D (orden_real p t i j v l e)) _
  obtain ⟨i,j,v,l,k,e,z⟩ := cobra a g w s
  have y := orden_real p t i j v l e
  have f := h i (j-i) (by omega) (by omega) (by omega)
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel v.le] at f
  have o := f y
  have a₀ := orden D (u j)
  unfold r at z
  omega

theorem traslada (h : Escapa x) (n : ℕ) : Escapa (U^[n] x) := by
  intro i j e
  change U^[i] (U^[n] x)=U^[j] (U^[n] x) at e
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at e
  exact Nat.add_right_cancel (show i+n=j+n from h e)

def techo (b : ℕ) := plazo (cantidad b) (escala (cantidad b))

theorem largo (p : Sitio x) (h : Escapa x) (u : Minimo x)
    (g : 2*16^cantidad b≤x) : Plazo x b (techo b) := by
  apply ascenso p u (D:=escala (cantidad b)) le_rfl
  intro i d a l _ e
  have v : U^[d] (U^[i] x)<U^[i] x := by
    refine lt_of_le_of_ne e (fun t=>?_ )
    rw [←Function.iterate_add_apply] at t
    have : d+i = i := h t
    omega
  exact baja (mantiene p i) v l (by rw [←Function.iterate_add_apply];exact g.trans (u _))

end CodexBMismoDibujoMasArriba
#print axioms CodexBMismoDibujoMasArriba.distancia
#print axioms CodexBMismoDibujoMasArriba.orden_real
#print axioms CodexBMismoDibujoMasArriba.ascenso
#print axioms CodexBMismoDibujoMasArriba.traslada
#print axioms CodexBMismoDibujoMasArriba.largo

