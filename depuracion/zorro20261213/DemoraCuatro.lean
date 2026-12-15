/- Tras la visita de cuatro pasos, toda fusión bajo el mismo techo
   tiene al menos 41 pasos por delante. -/
import DemoraDatos
import UnaVisita
namespace Franjas.Demora
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def contiene (w : Fila) (j d : Nat) (b : Banda) (k : Nat) : Bool :=
  w.z == j && w.c == d && w.r.1 ≤ b.1 && b.2 ≤ w.r.2 && w.k ≤ k

def sigue (w : Fila) (a : Nat) : Bool :=
  let j := indice w.z w.c a
  let d := distancia w.z w.c a
  let b := mover j a w.r
  Una.fuera w.z w.c a || tapa j d b ||
    franjas.any fun v => contiene v j d b (w.k+1)

def valida (w : Fila) : Bool :=
  w.z≤4 && 0<w.c && (40≤w.k || (sigue w 0 && sigue w 1))

set_option maxHeartbeats 150000000 in
theorem cierre : franjas.all valida = true := by decide +kernel

theorem demora {n x y p q h : Nat} {w : Fila} (hn : 500≤n)
    (l : Llega n x y p q h) (hw : w∈franjas)
    (f : Figura w.z w.c x y p q) (d : Dentro n x w.r) : 41 ≤ w.k+h := by
  induction h generalizing x y p q w with
  | zero =>
    have u := List.all_eq_true.mp cierre w hw
    simp only [valida,Bool.and_eq_true,decide_eq_true_eq] at u
    have t := antes l f u.1.2
    omega
  | succ h ih =>
    have u := List.all_eq_true.mp cierre w hw
    simp only [valida,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at u
    rcases u with ⟨⟨z,c⟩,k|⟨a,b⟩⟩
    · omega
    have m : Marco n (T x) (T y) := l.1 1 (by omega)
    have f' := (forma z c f (marcha x) (marcha y) m).1
    have d' := cubre hn f' (marcha x) m d
    have e : sigue w (x%2) := by
      rcases Nat.mod_two_eq_zero_or_one x with g|g <;> rw [g] <;> assumption
    simp only [sigue,Una.dentroPaso f m,Bool.false_or,Bool.or_eq_true] at e
    rcases e with t|t
    · exact (imposible hn (sellar hn f' d' t) (avanza l)).elim
    simp only [List.any_eq_true,contiene,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
    obtain ⟨v,hv,⟨⟨⟨⟨j,g⟩,lo⟩,hi⟩,pasos⟩⟩ := t
    have t' := ih (avanza l) hv (by rw [j,g]; exact f')
      ⟨Nat.le_trans (Nat.mul_le_mul_right n lo) d'.1,
       Nat.le_trans d'.2 (Nat.mul_le_mul_right n hi)⟩
    omega

theorem marca {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (g : Punto n i) : i+41≤h := by
  have e := (residuo hn l).2.1
  have b : (⟨0,11,(500,761),0⟩ : Fila) ∈ franjas := by
    rw [franjas]
    exact List.Mem.head _
  have u := demora (by omega : 500≤n) (Una.desplazar81 l i a) b
    (by simp [Figura,g.2.1.1,g.2.1.2.1])
    (by simp [Dentro]; have d := (l.1 i a).1; have := g.2.2.1; omega)
  change 41≤0+(h-i) at u
  omega

theorem prefijoCuatro {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    ∃ i m b, 28≤i ∧ i+41≤h ∧ Punto n i ∧ 5*i<n%2^i ∧ 0<m ∧ m<n%2^i ∧
      0<b ∧ b<2^i ∧ b=16*3^(peso i n-3) ∧
      (∀ t, iterar 4 (m+b*t)=iterar i (n%2^i+2^i*t)) ∧
      ∀ j, 0<j → En n j Vecinos → i<j := by
  obtain ⟨i,m,b,a,g,r⟩ := completa hn l
  exact ⟨i,m,b,g.1,marca hn l (Nat.le_of_lt a) g,g,r⟩

#print axioms cierre
#print axioms prefijoCuatro
end Franjas.Demora
