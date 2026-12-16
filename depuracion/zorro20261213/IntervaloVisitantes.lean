/- Ausencia de contactos en un intervalo de parámetros de una progresión.
   Se admiten dos relojes y un factor ternario para las fechas tempranas. -/
import ProgresionesVisitante
import EntradaDirecta
namespace IntervaloVisitantes
open Salidas TresUnos ProgresionesVisitante

theorem ancho {j b m : Nat} (p : b<m*2^j) :
    iterar j b < m*3^(peso j b) := by
  induction j generalizing b m with
  | zero => simpa [iterar,peso] using p
  | succ j ih =>
    have f : T b < (m*3^(b%2))*2^j := by
      rw [Nat.pow_succ,← Nat.mul_assoc] at p
      rcases Nat.mod_two_eq_zero_or_one b with h|h
      · rw [h,Nat.pow_zero,Nat.mul_one]
        unfold T; split <;> omega
      rw [h,Nat.pow_one,Nat.mul_right_comm]
      unfold T; split <;> omega
    rw [iterar,peso,Nat.add_comm (peso j _),Nat.pow_add,← Nat.mul_assoc]
    exact ih f

theorem limite (j b : Nat) : peso j b≤j := by
  induction j generalizing b with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have := ih (T b)
    rw [peso]
    omega

theorem propiedades {J : Nat} {p : Fila} (h : p ∈ tabla J) :
    p.b<p.a ∧ p.a ∣ 81*3^J := by
  obtain ⟨j,g,f⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨m,c⟩,t,w⟩ := List.mem_flatMap.mp f
  obtain ⟨s,e,rfl⟩ := List.mem_map.mp w
  have a := List.mem_range.mp e
  have b := List.mem_range.mp g
  simp only [inicios,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
  have z : m*s+c<m*2^j := by rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have r : m ∣ 81 := by rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  exact ⟨ancho z,Nat.mul_dvd_mul r (Nat.pow_dvd_pow 3 (Nat.le_trans (limite j (m*s+c)) (by omega)))⟩

theorem linea {z k d c u v : Nat} {p : Fila} (h : p.b<p.a) (w : u≤v)
    (a : ¬Dato p k z) (b : ¬Dato p (k+d*v) (z+p.a*c*v)) :
    ¬Dato p (k+d*u) (z+p.a*c*u) := by
  rintro ⟨l,f,e⟩
  have g : c*u≤l := by
    by_cases t : c*u≤l
    · exact t
    have y := Nat.mul_le_mul_left p.a (show l+1≤c*u by omega)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at y
    omega
  obtain ⟨r,t⟩ := Nat.exists_eq_add_of_le g
  rw [t,Nat.mul_add,← Nat.mul_assoc] at f e
  have z0 : z=p.a*r+p.b := by omega
  by_cases s : d≤p.q*c
  · have y := Nat.mul_le_mul_right u s
    exact a ⟨r,by omega,z0⟩
  obtain ⟨j,t0⟩ := Nat.exists_eq_add_of_le w
  have y := Nat.mul_le_mul_right j (show p.q*c≤d by omega)
  apply b
  refine ⟨c*v+r,?_,?_⟩
  · rw [Nat.mul_add,← Nat.mul_assoc,t0,Nat.mul_add,Nat.mul_add d]
    omega
  rw [Nat.mul_add,← Nat.mul_assoc,z0]
  omega

theorem sitio {J z k d a u v : Nat} (h : 81*3^J ∣ a) (w : u≤v)
    (e : ¬Reloj k J z) (f : ¬Reloj (k+d*v) J (z+a*v)) :
    ¬Reloj (k+d*u) J (z+a*u) := by
  rw [progresiones] at e f ⊢
  rintro ⟨p,t,g⟩
  obtain ⟨l,s⟩ := propiedades t
  obtain ⟨c,rfl⟩ := Nat.dvd_trans s h
  exact linea l w (fun m => e ⟨p,t,m⟩) (fun m => f ⟨p,t,m⟩) g

def Ausente (M B k L H J : Nat) := ∀ i, L≤i → i≤H →
    ¬Reloj k J (iterar i (M*k+B))

theorem intervalo {M B k D L H J u v : Nat} (w : u≤v)
    (g : 81*3^J ∣ M*3^(peso L (M*k+B))*D)
    (e : Ausente M B k L H J)
    (f : Ausente M B (k+2^H*D*v) L H J) :
    Ausente M B (k+2^H*D*u) L H J := by
  intro i a b
  obtain ⟨n,t⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨m,z⟩ := Nat.exists_eq_add_of_le b
  let C := M*3^(peso i (M*k+B))*D*2^m
  have h : 81*3^J ∣ C := by
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_trans g
    apply Nat.mul_dvd_mul_right
    apply Nat.mul_dvd_mul_left
    apply Nat.pow_dvd_pow
    rw [t,EntradaDirecta.sumarPeso]
    omega
  have r (j : Nat) :
      iterar i (M*(k+2^H*D*j)+B)=iterar i (M*k+B)+C*j := by
    have l : M*(k+2^H*D*j)+B=M*k+B+2^i*(M*2^m*D*j) := by
      rw [z,Nat.pow_add,Nat.mul_add,Nat.add_right_comm]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    rw [l,trasladar]
    unfold C
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have y := f i a b
  rw [r] at y ⊢
  exact sitio h w (e i a b) y

#print axioms propiedades
#print axioms intervalo
end IntervaloVisitantes
