/- Un prefijo que llega a su mínimo impone una segunda ventana,
   esta vez en el extremo de partida. -/
import VentanasHuella
namespace RetornoVentanas
open Salidas TresUnos

theorem retorno {a m j : Nat} (p : 0<m) (h : iterar j a=m)
    (l : ∀ t, t≤j → m≤iterar t a) :
    peso j a≤j ∧ 3^peso j a*a≤2^j*m ∧
    3*(2^j*m)≤3*(3^peso j a*a)+2^j*peso j a := by
  induction j generalizing a with
  | zero =>
    change a=m at h
    simp [h,peso]
  | succ j ih =>
    obtain ⟨t,u,v⟩ := ih (a:=T a) h (fun r e => l (r+1) (by omega))
    have r : m≤a := l 0 (by omega)
    have positivo : 0<2^j := Nat.pow_pos (by decide)
    rw [peso,Nat.pow_add,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
    refine ⟨by omega,?_⟩
    by_cases e : a%2=0
    · rw [e,Nat.pow_zero,Nat.one_mul]
      have f : a=2*T a := by unfold T; split <;> omega
      have z := congrArg (fun n => 3^peso j (T a)*n) f
      rw [Nat.mul_left_comm _ 2] at z
      rw [Nat.add_zero]
      constructor <;> omega
    rw [show a%2=1 by omega,Nat.pow_one]
    have f : 2*T a=3*a+1 := by unfold T; split <;> omega
    have z := congrArg (fun n => 3^peso j (T a)*n) f
    rw [Nat.mul_left_comm _ 2,Nat.mul_add,Nat.mul_one] at z
    have w : 3*3^peso j (T a)≤2*2^j := by
      apply Nat.le_of_mul_le_mul_right (c:=m) _ p
      have c := Nat.mul_le_mul_left (3^peso j (T a)) (by omega : 3*m≤2*T a)
      rw [Nat.mul_left_comm _ 3,Nat.mul_left_comm _ 2] at c
      rw [Nat.mul_assoc,Nat.mul_assoc]
      omega
    rw [Nat.mul_add _ _ 1,Nat.mul_one]
    constructor <;> omega

open InversaHuellas VentanasHuella RaicesGrafo HuellaPrefijo InduccionVecinas

def Sin (k H J : Nat) :=
    ∀ l a b, l<k → Lado l a → Objetivo k H b → ¬Huella J a b

def Banda (m j p a : Nat) :=
    m≤a ∧ p≤j ∧ 3^p*a≤2^j*m ∧ 3*(2^j*m)≤3*(3^p*a)+2^j*p

theorem permitido {l a : Nat} (u : Lado l a) (j : Nat) : iterar j a%3≠0 := by
  suffices h : ∀ x n, x%3≠0 → iterar n x%3≠0 from h _ _ (by unfold Lado at u; omega)
  intro x n
  induction n generalizing x with
  | zero => exact fun e => e
  | succ n ih =>
    intro e
    exact ih (T x) (by unfold T; split <;> omega)

theorem ampliarVentana {m J H n s : Nat} (h : J≤H) (p : Ventana m J n s) :
    Ventana m H n s := by
  obtain ⟨u,v,w,r,a,b,c,d,l,f⟩ := p
  exact ⟨u,v,w,r,a,by omega,by omega,d,
    Nat.le_trans l (Nat.mul_le_mul_left _ (by omega)),f⟩

/-- La tabla puede conservar sólo el menor tiempo de sufijo para cada m.
    El reloj H corresponde al objetivo y J al visitante. -/
theorem descartar {k H J L : Nat} (le : J≤H) (tabla : Nat → Nat → Prop)
    (grande : ∀ b s, Objetivo k H b → Inicio b s → 3^J*J<2^J*(s-1))
    (corto : ∀ b s, Objetivo k H b → Inicio b s →
      3^(L+1)*(3^J*(81*k-61+1))<4^(L+1)*(2^J*(s-1)))
    (cobertura : ∀ m i, m%3≠0 → m≤81*k-61 → i≤H → Posible k H L m i →
      ∃ r, r≤i ∧ tabla m r)
    (sinOrigen : ∀ m r, tabla m r → ∀ l a j p, l<k → Lado l a → j+r≤J →
      Banda m j p a → peso j a=p → iterar j a=m →
      (∀ t, t≤j → m≤iterar t a) → False) : Sin k H J := by
  intro l a b x u q visita
  have e : 0<a ∧ a≤81*k-61 := by unfold Lado at u; omega
  obtain ⟨j,i,n,s,o,v,c,d,h,f⟩ :=
    necesario e.1 e.2 visita (fun _ => grande _ _ q) (fun _ => corto _ _ q)
  have ml : iterar j a≤81*k-61 := Nat.le_trans (d 0 (by omega)) e.2
  have pos : Posible k H L (iterar j a) i := by
    refine ⟨n,s,b,v,q,c,?_,h,ampliarVentana le f⟩
    intro t ht
    rw [← sumar]
    exact d _ (by omega)
  have cop := permitido u j
  obtain ⟨r,t,p⟩ := cobertura _ _ cop ml (by omega) pos
  have min : ∀ z, z≤j → iterar j a≤iterar z a := fun _ ht => d _ (by omega)
  have bd : Banda (iterar j a) j (peso j a) a :=
    ⟨min 0 (by omega),retorno (by omega) rfl min⟩
  exact sinOrigen _ _ p l a j _ x u (by omega) bd rfl rfl min

theorem doble {k H J : Nat} (h : J≤H) (s : Sin k H J) : Doble k J := by
  have f : ∀ z, Lado k z → ¬Apoyada k J z := by
    rintro z v ⟨l,a,g,r,b,⟨i,u,p⟩,q⟩
    apply s _ _ b g r _ q
    rcases v with rfl|rfl
    · exact Or.inl ⟨i,by omega,p⟩
    exact Or.inr ⟨i,by omega,p⟩
  exact ⟨f _ (Or.inl rfl),f _ (Or.inr rfl)⟩

#print axioms retorno
#print axioms permitido
#print axioms ampliarVentana
#print axioms descartar
#print axioms doble
end RetornoVentanas
