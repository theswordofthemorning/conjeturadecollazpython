/- La entrada a la que se aplica el vector se puede elegir a distancia
   multiplicativa 43 incluso si el destino es par o periódico. -/
import RaicesConos
namespace IndiceOnce.Conos
open Salidas Copa Semillas
set_option maxHeartbeats 1500000

-- La misma tabla que Semillas.dos. Se retira la hipótesis de imparidad.
theorem dosLibres {y : Nat} (r : y%3≠0) :
    ∃ u v, Semillas.Hija y u ∧ Semillas.Hija y v ∧ u≠v ∧ 3*u≤16*y := by
  have casos : y%9=1 ∨ y%9=2 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 ∨ y%9=8 := by omega
  rcases casos with h|h|h|h|h|h
  · refine ⟨(4*y-1)/3,(16*y-1)/3,⟨⟨?_,1,?_⟩,?_,?_⟩,⟨⟨?_,3,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(2*y-1)/3,(8*y-1)/3,⟨⟨?_,0,?_⟩,?_,?_⟩,⟨⟨?_,2,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(4*y-1)/3,(64*y-1)/3,⟨⟨?_,1,?_⟩,?_,?_⟩,⟨⟨?_,5,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(8*y-1)/3,(32*y-1)/3,⟨⟨?_,2,?_⟩,?_,?_⟩,⟨⟨?_,4,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(16*y-1)/3,(64*y-1)/3,⟨⟨?_,3,?_⟩,?_,?_⟩,⟨⟨?_,5,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega
  · refine ⟨(2*y-1)/3,(32*y-1)/3,⟨⟨?_,0,?_⟩,?_,?_⟩,⟨⟨?_,4,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      (try unfold Apta) <;> omega

theorem corta {y : Nat} (r : y%3≠0) : ∃ u, Entrada y u ∧ 3*u≤64*y := by
  obtain ⟨u,v,⟨b,c,d⟩,⟨e,f,g⟩,s,_⟩ := dosLibres r
  by_cases a : Visita y u
  · exact ⟨v,⟨f,e,fun t => s (unica b e a t)⟩,g⟩
  exact ⟨u,⟨c,b,a⟩,d⟩

theorem cercana {y : Nat} (r : y%3≠0) : ∃ a, Raiz a ∧ Visita a y ∧ a≤43*y := by
  obtain ⟨u,t,l⟩ := corta r
  obtain ⟨k,e⟩ := reloj t.2.1
  have q := t.1.2.2
  by_cases z : u%3=2
  · exact ⟨u,⟨by omega,z,volver t⟩,⟨k+1,llegada e⟩,by omega⟩
  have d : iterar 1 (2*u)=u := by simpa [iterar] using (paso (x:=2*u) u (by omega))
  exact ⟨2*u,⟨by omega,by omega,anterior (volver t) d⟩,
    ⟨1+(k+1),by rw [sumar,d,llegada e]⟩,by omega⟩

theorem uniforme {y t D A B C K p q n m : Nat} {v : Nat → Nat} (r : y%3≠0)
    (w : Pesos p q D A B C) (f : Finita t D A B C K v)
    (l : ∀ j, j<3*t → m≤v j) (s : 43*y≤n) :
    m^q*n^p < (5*K*Cuenta y n)^q*(43*y)^p := by
  obtain ⟨a,h,e,u⟩ := cercana r
  have b := potencia w (todasFilas f) h (Nat.le_trans u s)
  have ht := f.largo
  have z := Nat.mod_lt a (show 0<9*t by omega)
  have ck : m≤valor t v a := l _ (by omega)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (n^p) (Nat.pow_le_pow_left ck q))
  apply Nat.lt_of_lt_of_le b
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (inclusion e n)) q)
    (Nat.pow_le_pow_left u p)

#print axioms dosLibres
#print axioms corta
#print axioms cercana
#print axioms uniforme
end IndiceOnce.Conos
