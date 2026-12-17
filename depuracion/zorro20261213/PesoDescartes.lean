/- Una masa binomial cubre tanto el árbol de pendientes
   como los cargos de un tramo previo al primer evento. -/
import PesoUmbral
namespace PesoDescartes
open PesoUmbral TiempoTecho DemoraDiadica CapasPrefijos
variable {n l d r t : Nat}

def masa (d r l : Nat) := 12^r*7^(d-r)*19^l

theorem paso (g : r≤d) (l : Nat) :
    masa (d+1) r l+masa (d+1) (r+1) l=masa d r (l+1) := by
  unfold masa
  rw [Nat.add_sub_add_right,show d+1-r=d-r+1 by omega,Nat.pow_succ 7,
    Nat.pow_succ 12,Nat.pow_succ 19]
  grind

theorem hoja (g : r≤n) (a : piso n≤r) : base n≤masa n r 0 := by
  unfold base masa
  rw [Nat.pow_zero,Nat.mul_one]
  exact EntropiaEntera.repartir (by decide) a (by omega)

theorem pendiente (p : d+l=n) (v : r≤d) :
    base n*BarreraInferior.arbol BarreraInferior.holgada l d r≤masa d r l := by
  induction l generalizing d r with
  | zero =>
    simp only [Nat.add_zero] at p
    subst n
    rw [BarreraInferior.arbol]
    split
    · rename_i g
      rw [Nat.mul_one]
      apply hoja v
      unfold BarreraInferior.holgada at g
      have t := of_decide_eq_true g
      apply Nat.le_of_not_lt
      intro u
      have z := Nat.pow_le_pow_right (by decide : 0<3) (Nat.succ_le_of_lt u)
      rw [Nat.pow_succ] at z
      have := ternaria d
      omega
    simp
  | succ l ih =>
    rw [BarreraInferior.arbol]
    split
    · rw [Nat.mul_add,← paso v]
      exact Nat.add_le_add (ih (by omega) (by omega)) (ih (by omega) (by omega))
    simp

theorem capa (p : d+l=n) (v : r+t≤d) :
    base n*ArbolPrefijos.arbol (piso n) t l d r≤(n+1)*masa d (r+t) l := by
  induction l generalizing d r with
  | zero =>
    simp only [Nat.add_zero] at p
    subst n
    rw [ArbolPrefijos.arbol]
    split
    · unfold LongitudBinomial.cargo
      by_cases f : r+t<piso d
      · rw [show r+t+1-piso d=0 by omega]; simp
      rw [Nat.mul_comm (base d)]
      exact Nat.mul_le_mul (by omega) (hoja v (by omega))
    simp
  | succ l ih =>
    rw [ArbolPrefijos.arbol]
    split
    · rw [Nat.mul_add,← paso v,Nat.mul_add (n+1),show r+t+1=r+1+t by omega]
      exact Nat.add_le_add (ih (by omega) (by omega)) (ih (by omega) (by omega))
    simp

theorem una (n : Nat) : superior n≤2^(cota n) := by
  have t := pendiente (d:=0) (r:=0) (l:=n) (n:=n) (by omega) (by omega)
  simp only [masa,Nat.sub_self,Nat.pow_zero,Nat.one_mul] at t
  have y := Nat.le_trans t (diecinueve n)
  rw [Nat.mul_comm (base n)] at y
  exact Nat.le_of_mul_le_mul_right y (positivo _)

theorem lentas (n : Nat) : acumulada n≤(n+1)*2^(cota n) := by
  unfold acumulada
  rw [← SumaParidades.constante]
  apply SumaParidades.comparar
  intro i u
  exact Nat.le_trans (una i) (Nat.pow_le_pow_right (by decide) (by unfold cota; omega))

theorem arboles (p : t+l=n) : bosque (piso n) l t≤l*((n+1)*2^(cota n)) := by
  induction l generalizing t with
  | zero => simp [bosque]
  | succ l ih =>
    rw [bosque,Nat.succ_mul]
    refine Nat.add_le_add (ih (by omega)) ?_
    have a := capa (r:=0) (t:=t) p (by omega)
    simp only [Nat.zero_add,masa,Nat.sub_self,Nat.pow_zero,Nat.mul_one] at a
    have b : 12^t*19^(l+1)≤19^n := by
      rw [← p,Nat.pow_add 19 t]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 12≤19) _)
    have c := Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.le_trans b (diecinueve n)))
    rw [Nat.mul_comm (base n),← Nat.mul_assoc] at c
    exact Nat.le_of_mul_le_mul_right c (positivo _)

theorem presupuesto (n : Nat) :
    bosque (piso n) n 0≤n*((n+1)*2^(cota n)) := arboles (by omega)

end PesoDescartes
#print axioms PesoDescartes.pendiente
#print axioms PesoDescartes.capa
#print axioms PesoDescartes.lentas
#print axioms PesoDescartes.presupuesto
