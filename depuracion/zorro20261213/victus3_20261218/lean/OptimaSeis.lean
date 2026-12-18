import UnicaSeis

/-! El socio de la progresión es el único que logra cualquiera de
los dos mínimos en el sitio común, tiempo o impares. -/
namespace OptimaSeis
open Salidas Reinicios FechaImpar CuatroImpares IdentidadBase
open BandaImpar RelojSeis UnicaSeis
set_option maxHeartbeats 23000000

variable {k m j z l h q : Nat}

theorem mitad {a u : Nat} (e : iterar j m=u) (mn : m<a) (p : a≤u) (r : u%3=1) :
    ∃ i, j=i+1 ∧ iterar i m=2*u ∧ peso i m=peso j m := by
  cases j with
  | zero => rw [iterar] at e; omega
  | succ j =>
    rw [ultimo,T] at e
    rw [peso_ultimo]
    split at e
    · exact ⟨j,rfl,by omega,by omega⟩
    omega

theorem unicoZ (tr : Todo l (Z k) z)
    (mn : m<n (P k)) (e : iterar j m=z) (p : peso j m≤33+l) :
    m=M k ∧ j=51+l := by
  induction l generalizing j z with
  | zero =>
    simp [Todo] at tr
    rw [show z=Z k by omega] at e
    exact primera mn e p
  | succ l ih =>
    have a := grande tr (by omega)
    have ini : RachaInversa.Rel izquierda k 0 0 (l+1) z := by
      simpa [RachaInversa.Rel,RachaInversa.Y,izquierda,Z,Todo] using tr
    cases j with
    | zero => rw [iterar] at e; omega
    | succ j =>
      rw [ultimo] at e
      rw [peso_ultimo] at p
      rw [← e] at ini
      rcases Nat.mod_two_eq_zero_or_one (iterar j m) with b|b
      · have eu : iterar j m=2*z := by
          unfold T at e
          rw [if_pos b] at e
          omega
        obtain ⟨i,hi,f,g⟩ := mitad eu mn (by omega) (by omega)
        have rel : RachaInversa.Rel izquierda k 2 3 (l+1) (iterar i m) := by
          unfold RachaInversa.Rel
          unfold Todo at tr
          rw [f,show 2*(2*z)+1+3=4*(z+1) by omega,Nat.mul_left_comm (2^_) 4,tr]
          change 4*(3^(l+1)*(Z k+1))=3^(l+1)*(4*(Z k+1))
          ac_rfl
        have c : RachaInversa.Estado izquierda 2 3 := ⟨by decide,40,desvios⟩
        have d : m<RachaInversa.N izquierda k := by
          change m<1076885558738335+3206175906594816*k
          unfold n P at mn
          omega
        exact False.elim (RachaInversa.excluir datos c rel d
          (show peso i m≤33+(l+1) by omega))
      have t := (RachaInversa.impar ini b).2
      have tr' : Todo l (Z k) (iterar j m) := by
        simpa [RachaInversa.Rel,RachaInversa.Y,izquierda,Z,Todo] using t
      obtain ⟨r,d⟩ := ih tr' rfl (by omega)
      exact ⟨r,by omega⟩

theorem minimo_peso (tr : Todo l (Z k) (4*q+2)) (pos : 1≤l)
    (mn : m<n (P k)) (e : iterar j m=3*q+2) (p : peso j m≤34+l) :
    m=M k ∧ j=53+l := by
  obtain ⟨a,b⟩ := grande tr pos
  cases j with
  | zero => rw [iterar] at e; omega
  | succ j =>
    rw [ultimo,T] at e
    rw [peso_ultimo] at p
    split at e
    · have := (cuatro tr pos).1 m j mn (by omega)
      omega
    have d : iterar j m=2*q+1 := by omega
    obtain ⟨i,g,f,u⟩ := mitad d mn (by omega) (by omega)
    rw [show 2*(2*q+1)=4*q+2 by omega] at f
    have r := unicoZ tr mn f (by omega)
    omega

end OptimaSeis

namespace OptimaSeis
open Salidas Reinicios FechaImpar CuatroImpares IdentidadBase
open BandaImpar RelojSeis UnicaSeis
variable {k m j z l h q : Nat}

theorem acorta (tr : Todo l (Z k) (4*q+2))
    (e : iterar j m=3*q+2) (lim : j≤53+l) (p : 35+l≤peso j m) :
    T m<n (P k) := by
  have r : 3^35*m≤2^53*(Z k+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=l))
    calc
      _ = 3^(35+l)*m := by rw [Nat.pow_add]; ac_rfl
      _ ≤ 3^peso j m*m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p)
      _ ≤ 2^j*iterar j m := Precio.inferior _ _
      _ ≤ 2^(53+l)*(4*q+2+1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) lim) (by omega)
      _ = 2^53*(2^l*(4*q+2+1)) := by rw [Nat.pow_add,Nat.mul_assoc]
      _ = 2^53*(3^l*(Z k+1)) := by rw [tr]
      _ = _ := by ac_rfl
  unfold Z at r
  unfold T n P
  split <;> omega

theorem minimo_tiempo (tr : Todo l (Z k) (4*q+2)) (pos : 1≤l)
    (mn : m<n (P k)) (e : iterar j m=3*q+2) (lim : j≤53+l) :
    m=M k ∧ j=53+l := by
  induction j generalizing m with
  | zero =>
    have a := grande tr pos
    rw [iterar] at e
    omega
  | succ j ih =>
    by_cases p : peso (j+1) m≤34+l
    · exact minimo_peso tr pos mn e p
    have a := acorta tr e lim (by omega)
    rw [iterar] at e
    have := ih a e (by omega)
    omega

theorem un_socio (tr : Todo l (Z k) z) (r : z%4=2) (pos : 1≤l)
    (mn : m<n (P k)) (e : iterar j m=iterar (44+l) (n (P k))) :
    (m=M k ∧ j=53+l) ∨ (53+l<j ∧ 34+l<peso j m) := by
  obtain ⟨q,rfl⟩ : ∃ q, z=4*q+2 := ⟨z/4,by omega⟩
  rw [(ambos tr).2.2.1] at e
  by_cases w : peso j m≤34+l
  · exact .inl (minimo_peso tr pos mn e w)
  by_cases d : j≤53+l
  · exact .inl (minimo_tiempo tr pos mn e d)
  exact .inr ⟨by omega,by omega⟩

theorem simultaneos (h : Nat) (li : 45≤h) :
    ∃ b, b<2^(h-42) ∧ ∀ v, let k:=b+2^(h-42)*v
      Aporte h k ∧ ∀ m j, m<n (P k) → iterar j m=iterar h (n (P k)) →
        (m=M k ∧ j=h+9) ∨ (h+9<j ∧ peso h (n (P k))+6<peso j m) := by
  obtain ⟨b,c,f⟩ := BandaImpar.salida 1867168932297745 (h-44)
  rw [show h-44+2=h-42 by omega] at c f
  refine ⟨b,c,?_⟩
  intro v k
  obtain ⟨z,e,r⟩ := f v
  have t : Todo (h-44) (Z k) z := e
  have a := primero t r (by omega)
  rw [show 44+(h-44)=h by omega] at a
  refine ⟨a,?_⟩
  intro m j mn eq
  have ok := un_socio t r (by omega) mn (j:=j) (by rwa [show 44+(h-44)=h by omega])
  obtain ⟨q,rfl⟩ : ∃ q, z=4*q+2 := ⟨z/4,by omega⟩
  have w := (ambos t).2.2.2.1
  rw [show 44+(h-44)=h by omega] at w
  omega
end OptimaSeis
#print axioms OptimaSeis.minimo_peso
#print axioms OptimaSeis.minimo_tiempo
#print axioms OptimaSeis.simultaneos
