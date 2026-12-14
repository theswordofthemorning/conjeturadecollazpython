/- La pregunta de Mersenne coincide con la de los aciertos en una sola rama de Q. -/
import RelojesLibres
namespace RamaVeinte
open Salidas Copa SieteRelojes Banda PruebaM

def y (n : Nat) := destino 20 n

theorem formula (n : Nat) : 4*y n+1=3^(2*n+4) := by
  unfold y
  rw [escala,Nat.pow_add,Nat.pow_mul]

theorem posicion (n : Nat) : y n=Segunda.Q (destino 0 n) := by
  rw [←Segunda.permanece]
  rfl

theorem salto (n d : Nat) : destino (y n) d=y (n+d) := CotaRama.concatenar _ _ _

theorem cima_par (n : Nat) : Junta (M (2*n+4)) (y n) := by
  have he : Z (2*n+4)=4*y n := by unfold Z; rw [←formula,Nat.add_sub_cancel]
  have hf := cima (2*n+4)
  rw [he] at hf
  exact TresUnos.trans (show Junta (M (2*n+4)) (4*y n) from ⟨2*n+4,0,hf⟩) (cuatro _)

theorem cima_impar (n : Nat) : Junta (M (2*n+3)) (y n) := by
  have hm : 3^(2*n+3)%4=3 := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod]
    simp
  have hp := SaltoTrece.pareja _ hm
  rw [←Nat.pow_succ',show (2*n+3).succ=2*n+4 by omega,←formula,Nat.add_sub_cancel] at hp
  exact TresUnos.trans (show Junta (M (2*n+3)) (Z (2*n+3)) from
    ⟨2*n+3,0,cima _⟩) (TresUnos.trans hp (cuatro _))

theorem llegada : Mersenne ↔ ∀ n, Llega (y n) := by
  constructor
  · intro h n
    exact (mismo_fin (cima_par n)).mp (h _ (by omega))
  intro h b hb
  by_cases he : b<3
  · exact (salida b).mpr (inicial hb (by omega))
  let n := (b-3)/2
  rcases (show b=2*n+3 ∨ b=2*n+4 by unfold n; omega) with e|e
  · rw [e]
    exact (mismo_fin (cima_impar n)).mpr (h n)
  rw [e]
  exact (mismo_fin (cima_par n)).mpr (h n)

theorem todos (h : Mersenne) (n d : Nat) : Junta (y n) (destino (y n) d) := by
  rw [salto]
  exact CotaRama.comun (llegada.mp h _) (llegada.mp h _)

theorem vecinos : Mersenne ↔ ∀ n, Junta (y n) (y (n+1)) := by
  constructor
  · intro h n
    rw [←salto]; exact todos h _ _
  intro h
  apply llegada.mpr
  intro n
  induction n with
  | zero => exact ⟨6,by decide⟩
  | succ n ih => exact (mismo_fin (h n)).mp ih

theorem siete : Mersenne ↔ ∀ n, Acierto (y n) := by
  constructor
  · exact fun h n => ⟨1,by decide,by decide,todos h n 1⟩
  intro h
  apply vecinos.mpr
  intro n
  rw [←salto]
  have ht := posicion n
  obtain ⟨q,_,hq⟩ := CotaRama.avanzar 20 n
  apply Retiro.par_tres (by rw [ht]; unfold Segunda.Q; omega) (by unfold y; omega)
  intro i _
  rw [salto]
  exact h _

theorem plazo_variable : Mersenne ↔ ∀ n, CotaRama.Rama (y n) := by
  constructor
  · intro h n
    refine ⟨1,by decide,?_⟩
    intro i _
    refine ⟨1,by decide,by decide,?_⟩
    rw [←CotaRama.concatenar,salto]
    exact todos h _ _
  intro h
  exact siete.mpr fun n => ⟨1,by decide,by decide,CotaRama.primero (h n)⟩

theorem demora (N A : Nat) (hn : A+1≤N) (ha : 0<A) :
    ∃ n, N≤n ∧ n<N+2^(A-1) ∧ ∀ d, 0<d → ∀ i j, i≤A → j≤A →
      iterar i (y n)≠iterar j (y (n+d)) := by
  obtain ⟨n,h1,h2,h3⟩ := Libres.cada_rama 20 N A hn ha
  refine ⟨n,h1,h2,?_⟩
  intro d hd i j hi hj
  rw [←salto]
  exact h3 d hd i j hi hj

#print axioms cima_par
#print axioms cima_impar
#print axioms siete
#print axioms plazo_variable
#print axioms demora
end RamaVeinte
