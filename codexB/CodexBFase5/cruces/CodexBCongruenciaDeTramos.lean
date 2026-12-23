import CodexBTramosDeUves

/- Codex B · Dos lecturas equivalentes del código, en los orígenes
   y en las uniones. Se puede calcular el módulo desde cualquiera
   de las dos ramas, incluso la mayor. -/
namespace CodexBCongruenciaDeTramos
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (corte cita sigue punta)
open CodexBResiduoDeLaUve
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y z i j m n : ℕ}
set_option maxHeartbeats 1550000

theorem espejo (h : Trazo x y n) : Trazo y x n := fun i l=>(h i l).symm

theorem junta (h : Trazo x y n) (g : Trazo y z n) : Trazo x z n :=
  fun i l=>(h i l).trans (g i l)

theorem recorta (h : Trazo x y n) (l : m≤n) : Trazo x y m :=
  fun i a=>h i (a.trans l)

theorem distancia : x ≡ y [MOD m] ↔ m∣Nat.dist x y := by
  rcases le_total x y with l|l
  · rw [Nat.dist_eq_sub_of_le l,Nat.modEq_iff_dvd' l]
  rw [Nat.dist_comm,Nat.dist_eq_sub_of_le l,←Nat.modEq_iff_dvd' l]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem codigo (f d : ℕ → ℕ) (a : ∀ x, 0<d x)
    (b : ∀ {x y}, viajero x → viajero y → f x=f y → x=y)
    (c : ∀ {x}, viajero x → ∀ n, f (eleva x n)=f x+d x*n)
    (p : viajero x) (q : viajero y) :
    Trazo x y n ↔ f x ≡ f y [MOD d x*2^reloj x n] := by
  have ax := a x
  have ay := a y
  let v := eleva y (2^reloj y n*(d x*2^reloj x n*(x+f x)))
  have h : Trazo y v n := (realiza q _ _).1
  have k : x≤v := by
    have e : 0<escala y := CodexBTraduceGanador.positivo _ _ _
    have t : x+f x≤escala y*(2^reloj y n*(d x*2^reloj x n*(x+f x))) :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity))
        (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_left _ e))
    unfold v eleva
    omega
  have g : f v=f y+d x*2^reloj x n*(d y*2^reloj y n*(x+f x)) := by
    unfold v
    rw [c q]
    ring
  have l : f x≤f v := by
    rw [g]
    have t : x+f x≤d x*2^reloj x n*(d y*2^reloj y n*(x+f x)) :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_left _ (by positivity))
    omega
  have r : f v ≡ f y [MOD d x*2^reloj x n] := by
    rw [g]
    exact Nat.add_mul_mod_self_left _ _ _
  constructor
  · intro u
    obtain ⟨i,t⟩ := (exacto p (mantiene q _) k).mp (junta u h)
    apply Nat.ModEq.trans _ r
    unfold v
    rw [t,c p,←mul_assoc]
    exact Eq.symm (Nat.add_mul_mod_self_left _ _ _)
  intro e
  obtain ⟨i,t⟩ := (Nat.modEq_iff_dvd' l).mp (e.trans r.symm)
  have u : v=eleva x (2^reloj x n*i) := b (mantiene q _) (mantiene p _) (by
    rw [c p,←mul_assoc,←t,Nat.add_sub_of_le l])
  exact junta (by rw [u];exact (realiza p _ _).1) (espejo h)

theorem positiva (v : ℕ) : 0<escala v :=
  CodexBTraduceGanador.positivo 45 (corte v) v

theorem cambia {x : ℕ} (_ : viajero x) (k : ℕ) : eleva x k=x+escala x*k := by
  rw [eleva]

theorem vertices (p : viajero x) (q : viajero y) :
    Trazo x y n ↔ x ≡ y [MOD escala x*2^reloj x n] :=
  codigo (n:=n) (fun v=>v) escala positiva
    (fun _ _ t=>t) cambia p q

theorem puntas (p : viajero x) (q : viajero y) :
    Trazo x y n ↔ punta x ≡ punta y [MOD M*2^reloj x n] :=
  codigo punta (fun _=>M) (fun _=>by unfold M;positivity)
    inyectiva (fun h n=>(salida h n).1) p q

end CodexBCongruenciaDeTramos
#print axioms CodexBCongruenciaDeTramos.distancia
#print axioms CodexBCongruenciaDeTramos.codigo
#print axioms CodexBCongruenciaDeTramos.vertices
#print axioms CodexBCongruenciaDeTramos.puntas
