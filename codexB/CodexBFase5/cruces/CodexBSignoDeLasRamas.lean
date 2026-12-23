import CodexBOrigenesCercanos
import CodexBBrechaDeNueve

/- Codex B · En cualquier cruce de hasta nueve unidades por brazo,
   el orden de los viajeros es el orden inverso de las pendientes.
   Los términos independientes no cambian la comparación. -/
namespace CodexBSignoDeLasRamas
open CodexBTextoDeUves CodexBFilasDeLectura CodexBRutaAbierta CodexBSufijoDeCinco
variable {x y z w i j a b : ℕ} {L K : List Pieza}

def factor (L K : List Pieza) := 2^(14*largo K)*3^(total L)

theorem igual_fecha (p : Ruta x z i) (q : Ruta x z j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (lt_irrefl z ((sube (anterior p q l.le)).2 (by omega))).elim
  · exact l
  exact (lt_irrefl z ((sube (anterior q p l.le)).2 (by omega))).elim

theorem igual_factor (p : lee L x z) (q : lee K x z) : factor L K=factor K L := by
  have t := igual_fecha (abre p) (abre q)
  have e := CodexBPrecioDeLectura.tritos_iguales t p q (Or.inl rfl)
  rw [factor,factor,t,e]

theorem error (n : L≠[]) (m : K≠[]) (p : lee L x z) (q : lee K y z) :
    factor K L*(y+1)<factor L K*(x+10) := by
  have f := (CodexBBandaDeCatorce.lista n p).2
  have g := (CodexBBandaDeCatorce.lista m q).1
  unfold factor
  rw [mul_assoc,mul_assoc]
  apply (Nat.mul_lt_mul_of_pos_left g (by positivity : 0<2^(14*largo L))).trans
  rw [mul_left_comm]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  exact (Nat.mul_lt_mul_of_pos_left (by omega : z+1<z+10) (by positivity)).trans f

theorem compara (h : b*(y+1)<a*(x+10)) (l : 500*(x+10)≤501*(y+1))
    (g : CodexBBrechaDeNueve.Separa a b) : b<a := by
  have ap : 0<a := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  rcases g with t|t
  · have u := Nat.mul_le_mul_right (y+1) t
    have v := Nat.mul_le_mul_left a l
    have p := Nat.mul_lt_mul_of_pos_left h (by decide : 0<500)
    rw [←mul_assoc,←mul_assoc] at p
    rw [mul_left_comm a,mul_left_comm a,←mul_assoc,←mul_assoc] at v
    omega
  omega

theorem mayor (p : lee L x z) (q : lee K y z) (i : largo L≤9) (j : largo K≤9) (h : x<y) :
    factor K L<factor L K := by
  have a : L≠[] := by
    intro u
    subst L;rw [lee] at p
    have := (sube (abre q)).1
    omega
  by_cases b : K=[]
  · subst K
    have t := (cadena a p).sube
    simpa only [tramo,factor,total,largo,mul_zero,pow_zero,mul_one,one_mul] using t
  have l : largo L≠largo K := fun t=>h.ne (CodexBExtremosUnicos.ultima_V t p q rfl).2
  exact compara (error a b p q) (CodexBOrigenesCercanos.distancia a b p q h)
    (CodexBBrechaDeNueve.diferencia l i j _ _)

theorem compara_ramas (p : lee L x z) (q : lee K y z) (i : largo L≤9) (j : largo K≤9) :
    x<y ↔ factor K L<factor L K := by
  refine ⟨mayor p q i j,?_⟩
  intro t
  rcases lt_trichotomy x y with l|rfl|l
  · exact l
  · exact (t.ne (igual_factor q p)).elim
  exact (t.not_ge (mayor q p j i l).le).elim

end CodexBSignoDeLasRamas
#print axioms CodexBSignoDeLasRamas.igual_fecha
#print axioms CodexBSignoDeLasRamas.igual_factor
#print axioms CodexBSignoDeLasRamas.compara_ramas
